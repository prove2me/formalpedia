-- Prove2me | Theorems.hex_96.hex_09.Thm_AgnosticTNS_Aux_STR_star_class_universal
-- name    : AgnosticTNS.Aux.STR.star_class_universal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:04:51.141135+00:00
-- url     : https://prove2.me/theorems/9609df7f-7fd7-4379-abe0-40c6a6afb4db
-- title:
--   On a star, $\mathcal S_d(T,d)$ contains every pure state
-- statement:
--   Let $T$ be the star on the vertex set $[n]$ with centre $c$, i.e. the graph whose edges are exactly the pairs $\{c,\ell\}$ with $\ell\neq c$, and let $d\ge1$. Then every pure $n$-qudit state $|\psi\rangle\in(\mathbb C^d)^{\otimes n}$ has a tree tensor network representation on $T$ with all bond dimensions equal to $d$:
--
--   $$
--   \mathcal S_d(T,d)=\bigl\{\,|\psi\rangle\in(\mathbb C^d)^{\otimes n}:\ \langle\psi|\psi\rangle=1\,\bigr\}.
--   $$
--
--   Place the amplitude tensor of $|\psi\rangle$ at the centre, and at each leaf the copy tensor that identifies the physical index with the virtual index of its edge.
--
--   This is the observation of Remark 5.17: although $\mathrm{tw}(T)=1$, the class $\mathcal S_d(T,d)$ contains every pure state, so agnostic learning on it is as hard as general pure-state tomography. A bound on treewidth alone therefore cannot give polynomial copy complexity.
--
--   **Formalization Note** The star is specified by the hypothesis $G.\mathrm{Adj}\,u\,v\iff u\neq v\wedge(u=c\vee v=c)$. Membership in `TNSchi d G d` means that a contraction of tensors on $(G,w)$ with $1\le w(e)\le d$ equals $\psi$, and that $\psi$ is a unit vector. Only the inclusion of all unit vectors is stated, since the reverse inclusion is part of the definition.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.17 (Why treewidth alone is insufficient), p.47

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
open AgnosticTNS

namespace AgnosticTNS.Aux.STR

theorem star_class_universal {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n)) (c : Fin n)
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ψ ∈ TNSchi d G d := by sorry

end AgnosticTNS.Aux.STR
