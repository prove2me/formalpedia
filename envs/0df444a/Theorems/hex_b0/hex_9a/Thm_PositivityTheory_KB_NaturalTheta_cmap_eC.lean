-- Prove2me | Theorems.hex_b0.hex_9a.Thm_PositivityTheory_KB_NaturalTheta_cmap_eC
-- name    : PositivityTheory.KB.NaturalTheta.cmap_eC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:59:00.263457+00:00
-- url     : https://prove2.me/theorems/b09a5610-db5e-59c6-b1cf-2e191e9663d3
-- title:
--   Natural Theta: cmap e C
-- statement:
--   The Natural Theta construction uses the cmap e C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L58-L72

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

theorem PositivityTheory.KB.NaturalTheta.cmap_eC {H : Type} [Group H] (f : G →* H) (n : ℕ) :
    cmap f n ∘ₗ (eC G n).toLinearMap =
      (eC H n).toLinearMap ∘ₗ
        (Finsupp.lmapDomain ℤ ℤ (fun (g : Fin n → G) i => f (g i))).baseChange ℝ := by sorry
