-- Prove2me | Theorems.hex_cd.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_aeval_fwd_96afa2b5ba1e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_aeval_fwd_96afa2b5ba1e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:59.962581+00:00
-- url     : https://prove2.me/theorems/cd7dbd89-3987-5ef5-a1e3-d1c9b8bb0fa1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank aeval fwd 96afa2b5ba1e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank aeval fwd 96afa2b5ba1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank aeval fwd 96afa2b5ba1e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank aeval fwd 96afa2b5ba1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L122-L130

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
  {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ}
  {N : Matrix (ι k₀) (Ix (Fin r)) ℤ} {x : Ix (Fin r) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_aeval_fwd_96afa2b5ba1e (h : IsBlockImage y k₀ M N x) {f : MRing ι} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) :
    aeval x (fwd k₀ N f) = aeval y f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«aeval_fwd» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_aeval_fwd_96afa2b5ba1e
