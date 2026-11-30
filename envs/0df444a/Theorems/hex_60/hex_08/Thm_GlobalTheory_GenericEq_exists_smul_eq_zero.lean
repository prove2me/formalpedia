-- Prove2me | Theorems.hex_60.hex_08.Thm_GlobalTheory_GenericEq_exists_smul_eq_zero
-- name    : GlobalTheory.GenericEq.exists_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:36.991817+00:00
-- url     : https://prove2.me/theorems/6008dd5a-69dd-5493-9635-8c90defd2fbd
-- title:
--   Generic Eq: exists smul eq zero
-- statement:
--   The Generic Eq construction uses the exists smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsScalMulEqZero.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsScalMulEqZero.lean#L36-L52

import Mathlib
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenDisjointImageOfIsConstructible
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericEq
open GenericIso

theorem GlobalTheory.GenericEq.exists_smul_eq_zero {R A : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (y : A) (H : ∀ x ∈ D, ∃ (K : Type) (_ : Field K) (_ : Algebra R K),
      x.asIdeal = RingHom.ker (algebraMap R K) ∧ (1 : K) ⊗ₜ[R] y = 0) :
    ∃ a : R, a ≠ 0 ∧ algebraMap R A a * y = 0 := by sorry
