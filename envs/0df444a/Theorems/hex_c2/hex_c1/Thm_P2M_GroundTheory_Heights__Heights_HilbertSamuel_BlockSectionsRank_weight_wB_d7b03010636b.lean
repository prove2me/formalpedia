-- Prove2me | Theorems.hex_c2.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_weight_wB_d7b03010636b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_weight_wB_d7b03010636b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:10.761196+00:00
-- url     : https://prove2.me/theorems/c2c162a8-469d-582a-b6c4-612c17d38b82
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank weight w B d7b03010636b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank weight w B d7b03010636b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank weight w B d7b03010636b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank weight w B d7b03010636b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L69-L74

import Mathlib
import Definitions.hex_99.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_dc.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockSectionsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockSectionsRank
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_weight_wB_d7b03010636b (c : (Σ k, ι k) →₀ ℕ) : Finsupp.weight wB c = fun k => ∑ i, c ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«weight_wB» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_weight_wB_d7b03010636b
