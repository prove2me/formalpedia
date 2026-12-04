-- Prove2me | Theorems.hex_92.hex_5a.Thm_GlobalTheory_GLq_HcClass_cnd_iff
-- name    : GlobalTheory.GLq.HcClass.cnd_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:27.502048+00:00
-- url     : https://prove2.me/theorems/925ae341-a471-574e-88fb-e42558d71a40
-- title:
--   Hc Class: cnd iff
-- statement:
--   The Hc Class construction uses the cnd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionRestrictionIsClassFunction.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionRestrictionIsClassFunction.lean#L60-L68

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcClass
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ}

theorem GlobalTheory.GLq.HcClass.cnd_iff (u : Gn g a) (v : Gn g b) (h₁ : Gn g a) (h₂ : Gn g b) (x : Gn g (a + b)) :
    Cnd (u * h₁ * u⁻¹) (v * h₂ * v⁻¹) (dg u v * x * (dg u v)⁻¹) ↔ Cnd h₁ h₂ x := by sorry
