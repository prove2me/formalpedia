-- Prove2me | Theorems.hex_7c.hex_40.Thm_GlobalTheory_ThK_UnipDom_Additive_incM_mulVec_incV
-- name    : GlobalTheory.ThK.UnipDom.Additive.incM_mulVec_incV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:09:58.043581+00:00
-- url     : https://prove2.me/theorems/7c409a31-c383-5c9a-ad9c-d99e178cd009
-- title:
--   Additive: inc M mul Vec inc V
-- statement:
--   The Additive construction uses the inc M mul Vec inc V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L17-L20

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.Additive.incM_mulVec_incV {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) (z : Fin n → E) :
    incM F A *ᵥ incV F z = incV F (A *ᵥ z) := by sorry
