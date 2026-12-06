-- Prove2me | Theorems.hex_a2.hex_f3.Thm_GlobalTheory_ThK_StepK_Low_inr_ne_upIx
-- name    : GlobalTheory.ThK.StepK.Low.inr_ne_upIx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:16.746029+00:00
-- url     : https://prove2.me/theorems/a2f35ff9-99f5-5aae-bc20-9b2e6ffcb2ce
-- title:
--   Low: inr ne up Ix
-- statement:
--   The Low construction uses the inr ne up Ix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LowInc.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LowInc.lean#L30-L30

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_ea.hex_e1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LowInc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.StepK GlobalTheory.ThK.StepK.Low
variable {R S : ℕ}

theorem GlobalTheory.ThK.StepK.Low.inr_ne_upIx (b : Ix R S) : Sum.inr 0 ≠ upIx b := by sorry
