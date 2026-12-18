-- Prove2me | Theorems.hex_b7.hex_1e.Thm_GlobalTheory_CuspOrth_pet_eq_zero_of_ne_of_hasCentChar
-- name    : GlobalTheory.CuspOrth.pet_eq_zero_of_ne_of_hasCentChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:20.911918+00:00
-- url     : https://prove2.me/theorems/b71ed1ba-c158-55b4-bdb6-12fed19f270f
-- title:
--   Cusp Orth: pet eq zero of ne of has Cent Char
-- statement:
--   The Cusp Orth construction uses the pet eq zero of ne of has Cent Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfNeOfHasCentChar.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfNeOfHasCentChar.lean#L10-L15

import Mathlib
import Definitions.hex_46.hex_4f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOneUnitary_14837e2dca937e24
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfNeOfHasCentChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CuspOrth

theorem GlobalTheory.CuspOrth.pet_eq_zero_of_ne_of_hasCentChar : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (μ : Measure (GA E a)) [μ.IsHaarMeasure] (π π' : CuspSub E a) (ω : HChar E), ω.IsUnitary →
    π.HasCentChar ω → π'.HasCentChar ω → CG.mk π ≠ CG.mk π' →
    ∀ φ ∈ π.V, ∀ φ' ∈ π'.V, pet (latticeGL E a) μ φ.1 φ'.1 = 0 := by sorry
