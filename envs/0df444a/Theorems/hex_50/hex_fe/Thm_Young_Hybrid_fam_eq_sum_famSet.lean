-- Prove2me | Theorems.hex_50.hex_fe.Thm_Young_Hybrid_fam_eq_sum_famSet
-- name    : Young.Hybrid.fam_eq_sum_famSet
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:19.629738+00:00
-- url     : https://prove2.me/theorems/50fea166-3fcc-5d9e-8961-cfa8dac324bd
-- title:
--   Lemma fam_eq_sum_famSet (module SideYoung)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem fam_eq_sum_famSet {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (ℓ : ℕ)
--       (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ ℓ → M) :
--       fam Qs ℓ f = ∑ x ∈ famSet Qs ℓ, f x.1 x.2.1 x.2.2
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dualBound_of_sideSieve`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SideYoung`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SideYoung.lean#L29-L36

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι' : Type*}

theorem Young.Hybrid.fam_eq_sum_famSet {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (ℓ : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ ℓ → M) :
    fam Qs ℓ f = ∑ x ∈ famSet Qs ℓ, f x.1 x.2.1 x.2.2 := by sorry
