-- Prove2me | Theorems.hex_5a.hex_39.Thm_GlobalTheory_ThK_StepK_Low_upIx_inj
-- name    : GlobalTheory.ThK.StepK.Low.upIx_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:27.844837+00:00
-- url     : https://prove2.me/theorems/5a39f418-fbce-54d0-b6d7-ce495060574f
-- title:
--   Low: up Ix inj
-- statement:
--   The Low construction uses the up Ix inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LowInc.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LowInc.lean#L32-L32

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

theorem GlobalTheory.ThK.StepK.Low.upIx_inj {a b : Ix R S} : upIx a = upIx b ↔ a = b := by sorry
