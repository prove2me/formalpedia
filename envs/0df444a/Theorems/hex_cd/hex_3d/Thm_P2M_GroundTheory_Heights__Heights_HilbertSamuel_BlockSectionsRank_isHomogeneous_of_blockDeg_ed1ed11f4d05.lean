-- Prove2me | Theorems.hex_cd.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_of_blockDeg_ed1ed11f4d05
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_of_blockDeg_ed1ed11f4d05
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:00.581409+00:00
-- url     : https://prove2.me/theorems/cd3d183e-d0ce-5cbc-93f5-fd720aca0f15
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous of block Deg ed1ed11f4d05: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous of block Deg ed1ed11f4d05 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Homogeneous of block Deg ed1ed11f4d05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L54-L59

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_of_blockDeg_ed1ed11f4d05 {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) :
    f.IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«isHomogeneous_of_blockDeg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isHomogeneous_of_blockDeg_ed1ed11f4d05
