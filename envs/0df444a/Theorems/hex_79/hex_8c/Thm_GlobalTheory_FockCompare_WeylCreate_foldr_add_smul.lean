-- Prove2me | Theorems.hex_79.hex_8c.Thm_GlobalTheory_FockCompare_WeylCreate_foldr_add_smul
-- name    : GlobalTheory.FockCompare.WeylCreate.foldr_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:21:46.676273+00:00
-- url     : https://prove2.me/theorems/798cdff3-eff6-56fb-a8a1-a277092ed977
-- title:
--   Weyl Create: foldr add smul
-- statement:
--   The Weyl Create construction uses the foldr add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L22-L27

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_d9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylCreate
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {a : I → Module.End ℂ M}

theorem GlobalTheory.FockCompare.WeylCreate.foldr_add_smul (l : List I) (β : ℂ) (x y : M) :
    l.foldr (fun i x => a i x) (x + β • y) =
      l.foldr (fun i x => a i x) x + β • l.foldr (fun i x => a i x) y := by sorry
