-- Prove2me | Theorems.hex_58.hex_9f.Thm_ChenCapacityTerminals_Exact_Cert_flow_certificate_cuts
-- name    : ChenCapacityTerminals.Exact.Cert.flow_certificate_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:29:34.027134+00:00
-- url     : https://prove2.me/theorems/589f0b4b-fb94-49dc-b876-a6d202a1973e
-- title:
--   Corollary 2.4: sink cuts of the certificate network have capacity $f(X)+w(N\setminus X)$, and all reach the demand iff (2)
-- statement:
--   This is the cut side of Corollary 2.4 (an independently checkable flow certificate): "When $0<L\le\lambda$, the vertices of $P\cup\{r\}$ can jointly deliver $Lb(v)/(C_dt)$ units to every remaining vertex. *Proof.* Identify these sources. Give each remaining vertex an arc to a new sink of capacity $Lb(v)/(C_dt)$. Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set $X$ disjoint from the sources with $f(X)<Lb(X)/(C_dt)$, contradicting (2)."
--
--   Split the vertices into the sources $\mathrm{Src}=P\cup\{r\}$ and the remaining vertices $N$. Let $C_dt>0$ and $w(v)=Lb(v)/(C_dt)$. The auxiliary network consists of
--   1. the original arcs, and
--   2. a new sink $z$ with an arc $v\to z$ of capacity $w(v)$ for every $v\in N$.
--
--   A cut is a sink side $Y$ that contains $z$ and no source. Write $X=Y\cap N$ for its remaining vertices.
--
--   1. **Cut identity.** The capacity entering $Y$ is
--   $$\operatorname{cap}(Y)=f(X)+w(N\setminus X).$$
--   2. **Equivalence.** Every such cut has capacity at least the total demand $w(N)$ if and only if inequality (2) holds on the sets avoiding the sources:
--   $$L\,b(X)\le C_dt\,f(X)\quad\text{for all }X\subseteq N .$$
--
--   By max-flow/min-cut, all sink arcs can then be saturated, which is the certificate.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, Corollary 2.4 (An independently checkable flow certificate) and its proof.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Cert

open Finset in
theorem flow_certificate_cuts {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (N Src : Finset V) (hcover : ∀ v, v ∈ N ∨ v ∈ Src) (hdisj : Disjoint N Src)
    (b : V → ℕ) (L Cd t : ℝ) (hCt : 0 < Cd * t) :
    -- in the auxiliary network (original arcs plus an arc v → sink of capacity L b(v)/(Cd t)
    -- for every remaining vertex v ∈ N), a cut whose sink side Y contains the sink and no source
    -- has capacity f(X) + w(N \ X), where X is the set of remaining vertices on the sink side ...
    (∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y) →
      ((arcs.disjSum N).sum fun a =>
        if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
           Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
        then Sum.elim c (fun v => L * b v / (Cd * t)) a else 0) =
      (arcs.sum fun e =>
          if tl e ∉ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) ∧
             hd e ∈ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) then c e else 0) +
        (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∉ Y).sum fun v => L * b v / (Cd * t)) ∧
    -- ... so every such cut has capacity at least the total demand iff inequality (2) holds
    ((∀ X ⊆ N, L * (X.sum fun v => (b v : ℝ)) ≤
        Cd * t * arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ↔
      ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y) →
        (N.sum fun v => L * b v / (Cd * t)) ≤
          (arcs.disjSum N).sum fun a =>
            if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
               Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
            then Sum.elim c (fun v => L * b v / (Cd * t)) a else 0) := by sorry

end ChenCapacityTerminals.Exact.Cert
