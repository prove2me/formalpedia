-- Prove2me | Theorems.hex_d9.hex_03.Thm_PositivityTheory_KB_NaturalTheta_pz_surjective
-- name    : PositivityTheory.KB.NaturalTheta.pz_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:38.905234+00:00
-- url     : https://prove2.me/theorems/d903988c-36d8-5cb3-a976-c438af9c9987
-- title:
--   Natural Theta: pz surjective
-- statement:
--   The Natural Theta construction uses the pz surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ICyclesInjective.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ICyclesInjective.lean#L66-L77

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
variable (k : ℕ)
set_option backward.isDefEq.respectTransparency false

theorem PositivityTheory.KB.NaturalTheta.pz_surjective : Function.Surjective (pz G k) := by sorry
