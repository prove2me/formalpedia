-- Prove2me | Theorems.hex_9f.hex_60.Thm_PositivityTheory_KB_NaturalTheta_eC_single
-- name    : PositivityTheory.KB.NaturalTheta.eC_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:38.276475+00:00
-- url     : https://prove2.me/theorems/9f604418-0660-5792-87a8-73f2c20c89a2
-- title:
--   Natural Theta: e C single
-- statement:
--   The Natural Theta construction uses the e C single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L33-L40

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
omit [Group G]

theorem PositivityTheory.KB.NaturalTheta.eC_single (n : ℕ) (r : ℝ) (g : Fin n → G) (a : ℤ) :
    eC G n (r ⊗ₜ Finsupp.single g a) = Finsupp.single g ((a : ℝ) * r) := by sorry
