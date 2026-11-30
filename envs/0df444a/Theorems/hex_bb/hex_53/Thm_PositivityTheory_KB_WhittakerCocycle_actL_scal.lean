-- Prove2me | Theorems.hex_bb.hex_53.Thm_PositivityTheory_KB_WhittakerCocycle_actL_scal
-- name    : PositivityTheory.KB.WhittakerCocycle.actL_scal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:00:02.274728+00:00
-- url     : https://prove2.me/theorems/bb5381af-268f-5316-9c41-8c4011dc133d
-- title:
--   Whittaker Cocycle: act L scal
-- statement:
--   The Whittaker Cocycle construction uses the act L scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L68-L88

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle

theorem PositivityTheory.KB.WhittakerCocycle.actL_scal {L : Type} [Field L] [NumberField L] {N : ℕ} (s : InfinitePlace L → ℂˣ)
    (hs : ∀ w w', ‖(s w : ℂ)‖ = ‖(s w' : ℂ)‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : HS L N, actL (scal L N s) h = r • h := by sorry
