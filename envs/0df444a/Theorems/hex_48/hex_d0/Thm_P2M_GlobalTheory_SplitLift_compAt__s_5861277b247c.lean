-- Prove2me | Theorems.hex_48.hex_d0.Thm_P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c
-- name    : P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:20.760066+00:00
-- url     : https://prove2.me/theorems/48d03fe1-c157-50d4-b0e0-f9b00407d406
-- title:
--   P2 M Global Theory Split Lift comp At  s 5861277b247c: P2 M Global Theory Split Lift comp At  s 5861277b247c
-- statement:
--   The P2 M Global Theory Split Lift comp At  s 5861277b247c construction uses the P2 M Global Theory Split Lift comp At  s 5861277b247c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L73-L75

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c (s : SplitPlace L) (a : s.v.adicCompletion L⁺) {w : HeightOneSpectrum (𝓞 L⁺)}
    (hw : w ≠ s.v) : compAt L w (ιs s a) = 0 := by sorry

alias «GlobalTheory».«SplitLift».«compAt_ιs» := P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c
