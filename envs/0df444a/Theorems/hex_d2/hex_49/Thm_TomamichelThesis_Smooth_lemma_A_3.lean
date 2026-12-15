-- Prove2me | Theorems.hex_d2.hex_49.Thm_TomamichelThesis_Smooth_lemma_A_3
-- name    : TomamichelThesis.Smooth.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:49.239638+00:00
-- url     : https://prove2.me/theorems/d2493f29-d349-5f5b-b1cc-eaf4f25cfd3f
-- title:
--   Lemma A.3 — for ρ = Π_XX′ τ Π_XX′: H_min(XA|X′B)_τ ≤ H_min(XA|X′B)_ρ ≤ H_min(A|XX′B)_ρ
-- statement:
--   Let $\tau\in\mathcal S_\le(\mathcal H_{XX'AB})$, where $\mathcal H_X\cong\mathcal H_{X'}$ carry the same basis $\{|x\rangle\}$, and let $\rho=\Pi_{XX'}\tau\Pi_{XX'}$ be the corresponding coherent classical state, $\Pi_{XX'}=\sum_x|x\rangle\langle x|_X\otimes|x\rangle\langle x|_{X'}$. If $\rho\neq0$, then
--   $$H_{\min}(XA|X'B)_\tau\le H_{\min}(XA|X'B)_\rho\le H_{\min}(A|XX'B)_\rho.$$
--
--   Differences from the source:
--   - encoding: $\rho=\Pi_{XX'}\tau\Pi_{XX'}$ called a (coherent classical) state, its min-entropies taken → hypothesis `Π τ Π ≠ 0`; reason: Definition 4.1 (p. 58) defines $H_{\min}$ on $\mathcal S_\le$, which excludes the zero operator (p. 35); $\Pi\tau\Pi$ is positive with trace at most $\operatorname{tr}\tau\le1$, so the hypothesis is exactly $\rho\in\mathcal S_\le$ and only excludes the case where the source's quantity is undefined (BRIEF pitfall)
--   - encoding: systems $X,X',A,B$ and the bipartitions $XA|X'B$, $A|XX'B$ → index `(x × a) × (x × b)` for $XA|X'B$; `moveX` regroups to `a × (x × (x × b))` for $A|XX'B$; reason: Lean convention; a reordering of tensor factors, same instances
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.3, p. 154

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Lemma A.3**, arXiv:1203.2142v2, p. 154. Let `τ ∈ S≤(H_{XX′AB})` (grouped as `(XA)(X′B)`)
and let `ρ = Π_{XX′} τ Π_{XX′}` be the corresponding coherent classical state, with `ρ ≠ 0` so that
`ρ ∈ S≤` and its min-entropies are defined (Definition 4.1). Then
`H_min(XA|X′B)_τ ≤ H_min(XA|X′B)_ρ ≤ H_min(A|XX′B)_ρ`. -/
theorem lemma_A_3 {x a b : Type} [Fintype x] [Fintype a] [Fintype b]
    [DecidableEq x] [DecidableEq a] [DecidableEq b]
    (τ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) (hτ : TomamichelThesis.MinMax.IsSubnormalized τ)
    (hρ : coherentProj x a b * τ * coherentProj x a b ≠ 0) :
    TomamichelThesis.MinMax.Hmin τ ≤ TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ∧
      TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ≤
        TomamichelThesis.MinMax.Hmin (moveX (coherentProj x a b * τ * coherentProj x a b)) := by sorry

end TomamichelThesis.Smooth
