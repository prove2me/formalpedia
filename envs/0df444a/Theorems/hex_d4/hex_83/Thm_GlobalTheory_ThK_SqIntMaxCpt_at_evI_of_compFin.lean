-- Prove2me | Theorems.hex_d4.hex_83.Thm_GlobalTheory_ThK_SqIntMaxCpt_at_evI_of_compFin
-- name    : GlobalTheory.ThK.SqIntMaxCpt.at_evI_of_compFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:01.465491+00:00
-- url     : https://prove2.me/theorems/d4833776-8314-51fd-82e3-6b6e6a6640ed
-- title:
--   Sq Int Max Cpt: at ev I of comp Fin
-- statement:
--   The Sq Int Max Cpt construction uses the at ev I of comp Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L131-L139

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SqIntMaxCpt
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped Matrix TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.SqIntMaxCpt.at_evI_of_compFin {z : AE F E} (h : ∀ v, compFin F E v z = 0) : At (evI F) z := by sorry
