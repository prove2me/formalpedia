-- Prove2me | Theorems.hex_94.hex_d2.Thm_GlobalTheory_St_G_LvlZero_prVec_sub_one_mulVec
-- name    : GlobalTheory.St.G.LvlZero.prVec_sub_one_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:17:06.751593+00:00
-- url     : https://prove2.me/theorems/94d26557-9646-59bd-b426-0841e1223f04
-- title:
--   Lvl Zero: pr Vec sub one mul Vec
-- statement:
--   The Lvl Zero construction uses the pr Vec sub one mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicFrameLevelConjFormLevelWithCharacters.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicFrameLevelConjFormLevelWithCharacters.lean#L55-L61

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryOfFiniteSupportStatement
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlaceStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_48.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitaryStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalLevelCharacterMatchAtTypePrimeStatement
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocalStatement
import Definitions.hex_f3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepLevelTLat
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LvlZero
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.St.G.LvlZero.prVec_sub_one_mulVec (v : HeightOneSpectrum (𝓞 F)) (y : GL (Fin n) (E ⊗[F] Ad F))
    (x : Fin n → E ⊗[F] Ad F) :
    prVec v ((y.1 - 1) *ᵥ x) = ((bc (prV (E := E) v) y).1 - 1) *ᵥ prVec v x := by sorry
