-- Prove2me | Theorems.hex_c1.hex_d7.Thm_PositivityTheory_KB_JoinReconstruction_Hk_finv_scal
-- name    : PositivityTheory.KB.JoinReconstruction.Hk_finv_scal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:09.902077+00:00
-- url     : https://prove2.me/theorems/c1d79e19-745e-5146-82c6-477990b0a9af
-- title:
--   Join Reconstruction: Hk finv scal
-- statement:
--   The Join Reconstruction construction uses the Hk finv scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/Lemmas.lean#L188-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/Lemmas.lean#L188-L203

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.JoinReconstruction.Hk_finv_scal {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hω : ∀ s, FInv ω (scal L N s))
    (s : InfinitePlace L → ℂˣ) : FInv (Hk q ω) (scal L N s) := by sorry
