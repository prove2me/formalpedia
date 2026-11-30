-- Prove2me | Theorems.hex_b4.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_fwd_0502dde8a9b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_fwd_0502dde8a9b3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:59.384359+00:00
-- url     : https://prove2.me/theorems/b4728f17-cc62-5e0d-a733-df2b18a6109d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous fwd 0502dde8a9b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous fwd 0502dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous fwd 0502dde8a9b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous fwd 0502dde8a9b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L61-L65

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_fwd_0502dde8a9b3 (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) {f : MRing ι} {n : ℕ}
    (hf : IsMultiHomog f (blockDeg k₀ n)) : (fwd k₀ N f).IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«isHomogeneous_fwd» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_fwd_0502dde8a9b3
