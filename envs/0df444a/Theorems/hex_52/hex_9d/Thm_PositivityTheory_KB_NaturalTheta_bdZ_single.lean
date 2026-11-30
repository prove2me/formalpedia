-- Prove2me | Theorems.hex_52.hex_9d.Thm_PositivityTheory_KB_NaturalTheta_bdZ_single
-- name    : PositivityTheory.KB.NaturalTheta.bdZ_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:59:00.911195+00:00
-- url     : https://prove2.me/theorems/529dea70-a981-53cd-b818-7c0eb0b04992
-- title:
--   Natural Theta: bd Z single
-- statement:
--   The Natural Theta construction uses the bd Z single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/Chains.lean#L18-L26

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

theorem PositivityTheory.KB.NaturalTheta.bdZ_single (m : ℕ) (g : Fin (m + 1) → G) (a : ℤ) :
    bdZ G m (Finsupp.single g a) = Finsupp.single (fun i => g i.succ) a +
      ∑ j : Fin (m + 1),
        Finsupp.single (Fin.contractNth j (· * ·) g) ((-1 : ℤ) ^ ((j : ℕ) + 1) * a) := by sorry
