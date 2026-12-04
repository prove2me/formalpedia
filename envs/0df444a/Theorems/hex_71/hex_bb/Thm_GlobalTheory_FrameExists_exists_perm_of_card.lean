-- Prove2me | Theorems.hex_71.hex_bb.Thm_GlobalTheory_FrameExists_exists_perm_of_card
-- name    : GlobalTheory.FrameExists.exists_perm_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:19:56.253485+00:00
-- url     : https://prove2.me/theorems/71bbf4a0-3f99-5bba-915f-43b68ff38d03
-- title:
--   Frame Exists: exists perm of card
-- statement:
--   The Frame Exists construction uses the exists perm of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameExistsSignCompat.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameExistsSignCompat.lean#L40-L54

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_4c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSignatureBlocksOfVectorAndFrame
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_91.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameExistsSignCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameExists

theorem GlobalTheory.FrameExists.exists_perm_of_card {n : ℕ} {ε η : Fin n → Bool}
    (h : Nat.card {a // ε a = true} = Nat.card {a // η a = true}) :
    ∃ σ : Fin n ≃ Fin n, ∀ a, ε (σ a) = η a := by sorry
