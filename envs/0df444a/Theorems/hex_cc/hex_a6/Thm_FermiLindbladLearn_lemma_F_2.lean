-- Prove2me | Theorems.hex_cc.hex_a6.Thm_FermiLindbladLearn_lemma_F_2
-- name    : FermiLindbladLearn.lemma_F_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:16.956528+00:00
-- url     : https://prove2.me/theorems/cca6e6db-60b2-50b7-8564-0b384717281b
-- title:
--   Lemma F.2 — even CAR support growth: $\tilde{\mathcal L}_e^\dagger(X)=0$ if $e\cap U=\emptyset$, else even, on $U\cup e$, $\|\cdot\|_2\le\|\mathcal L_e^\dagger\|_{2\to2}\|X\|_2$
-- statement:
--   Let $\mathcal L_e$ be a local term from Definition 3.1 and $\tilde{\mathcal L}_e$ its fermionic extension by $n\ge0$ idle modes. Let $X$ be an even observable supported on a mode set $U$ (which may include idle modes). Then $\tilde{\mathcal L}_e^\dagger(X)=0$ if $e\cap U=\emptyset$. Otherwise $\tilde{\mathcal L}_e^\dagger(X)$ is even, supported on $U\cup e$, and $\|\tilde{\mathcal L}_e^\dagger(X)\|_2\le\|\mathcal L_e^\dagger\|_{2\to2}\|X\|_2$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma F.2, p. 46

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Lemma F.2 (Even CAR support growth), arXiv:2610.00448v1, p. 46. Let `L_e` be a local term of
Definition 3.1 on the region `e ⊆ [m]` and `L̃_e` its fermionic extension by `n ≥ 0` idle modes.
Let `X` be an even observable supported on a mode set `U ⊆ [m+n]` (which may include idle modes).
Then `L̃_e†(X) = 0` if `e ∩ U = ∅`; otherwise `L̃_e†(X)` is even, supported on `U ∪ e`, and
`‖L̃_e†(X)‖₂ ≤ ‖L_e†‖_{2→2} ‖X‖₂`. -/
theorem lemma_F_2 {m : ℕ} (n : ℕ) (e : Finset (Fin m)) (τ : TermData m) (hpsd : TermPSD e τ)
    (U : Finset (Fin (m + n))) (X : MOp (m + n)) (hXh : X.IsHermitian) (hXe : IsEven X)
    (hXU : InAlg U X) :
    (Disjoint (e.map (Fin.castAddEmb n)) U →
      app (adjHS (ext n (termSuper e τ))) X = 0) ∧
    (¬ Disjoint (e.map (Fin.castAddEmb n)) U →
      IsEven (app (adjHS (ext n (termSuper e τ))) X) ∧
      InAlg (U ∪ e.map (Fin.castAddEmb n)) (app (adjHS (ext n (termSuper e τ))) X) ∧
      hsNorm (app (adjHS (ext n (termSuper e τ))) X) ≤
        norm22 (adjHS (termSuper e τ)) * hsNorm X) := by sorry

end FermiLindbladLearn
