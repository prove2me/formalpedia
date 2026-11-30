-- Prove2me | Theorems.hex_b8.hex_5e.Thm_PositivityTheory_KB_WhittakerCocycle_isOpen_posW
-- name    : PositivityTheory.KB.WhittakerCocycle.isOpen_posW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:00:01.776139+00:00
-- url     : https://prove2.me/theorems/b85e7941-852c-5d2f-b79f-23be2124ec2e
-- title:
--   Whittaker Cocycle: is Open pos W
-- statement:
--   The Whittaker Cocycle construction uses the is Open pos W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L29-L49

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

theorem PositivityTheory.KB.WhittakerCocycle.isOpen_posW {L : Type} [Field L] [NumberField L] {N : ℕ} (w : InfinitePlace L) :
    IsOpen {h : HS L N | (mat h w).PosDef} := by sorry
