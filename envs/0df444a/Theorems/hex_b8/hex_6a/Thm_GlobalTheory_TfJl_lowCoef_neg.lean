-- Prove2me | Theorems.hex_b8.hex_6a.Thm_GlobalTheory_TfJl_lowCoef_neg
-- name    : GlobalTheory.TfJl.lowCoef_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:27:52.449573+00:00
-- url     : https://prove2.me/theorems/b86a5698-2ec3-59d2-90e7-baeefe7ed5b9
-- title:
--   Tf Jl: low Coef neg
-- statement:
--   The Tf Jl construction uses the low Coef neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HolCuspLevDeltaNeBot.lean#L454-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HolCuspLevDeltaNeBot.lean#L454-L461

import Mathlib
import Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HoloOcc
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsHoloDelta
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
open GlobalTheory GlobalTheory.TfJl

theorem GlobalTheory.TfJl.lowCoef_neg (k : ℕ) (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) : lowCoef k s (-g) = (-1) ^ k * lowCoef k s g := by sorry
