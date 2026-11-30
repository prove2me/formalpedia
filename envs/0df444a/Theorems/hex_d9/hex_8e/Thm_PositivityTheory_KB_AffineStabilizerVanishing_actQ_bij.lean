-- Prove2me | Theorems.hex_d9.hex_8e.Thm_PositivityTheory_KB_AffineStabilizerVanishing_actQ_bij
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.actQ_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:13.921138+00:00
-- url     : https://prove2.me/theorems/d98e6918-bfa1-5801-9ae7-01e609d6eb26
-- title:
--   Affine Stabilizer Vanishing: act Q bij
-- statement:
--   The Affine Stabilizer Vanishing construction uses the act Q bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Formal.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Formal.lean#L53-L58

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_bd.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Formal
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
variable {G K : Type} [Group G] [Group K]

theorem PositivityTheory.KB.AffineStabilizerVanishing.actQ_bij (s : Subgroup G) (g : G) : Function.Bijective fun c => actQ s c g := by sorry
