-- Prove2me | Theorems.hex_76.hex_b1.Thm_PositivityTheory_KB_LargePrimeDiscriminant_isCyc_cmap
-- name    : PositivityTheory.KB.LargePrimeDiscriminant.isCyc_cmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:07.796133+00:00
-- url     : https://prove2.me/theorems/76b1c3a9-2a75-5984-9cff-d258b341d545
-- title:
--   Large Prime Discriminant: is Cyc cmap
-- statement:
--   The Large Prime Discriminant construction uses the is Cyc cmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveDiscriminants/IsPrimCmap.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveDiscriminants/IsPrimCmap.lean#L13-L16

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Mathlib
import Definitions.hex_66.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_ResRing
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.LargePrimeDiscriminant

theorem PositivityTheory.KB.LargePrimeDiscriminant.isCyc_cmap (hC : SChain) {G H : Type} [Group G] [Group H] (f : G →* H) {m : ℕ}
    {z : Chn G (m + 1)} (hz : IsCyc z) : IsCyc (cmap f (m + 1) z) := by sorry
