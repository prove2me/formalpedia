-- Prove2me | Theorems.hex_d6.hex_14.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_neg
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.dC_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:16.412009+00:00
-- url     : https://prove2.me/theorems/d6145432-1773-51bc-895a-b711f889d523
-- title:
--   Affine Stabilizer Vanishing: d C neg
-- statement:
--   The Affine Stabilizer Vanishing construction uses the d C neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L167-L169

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB

theorem PositivityTheory.KB.AffineStabilizerVanishing.dC_neg {Y : Type} {m : ℕ} (P : (Fin (m + 1) → Y) → ℝ) (y : Fin (m + 2) → Y) :
    dC (fun x => -P x) y = -dC P y := by sorry
