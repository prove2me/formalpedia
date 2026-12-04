-- Prove2me | Theorems.hex_b4.hex_f6.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_blocks_of_inG
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.blocks_of_inG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:54:24.101051+00:00
-- url     : https://prove2.me/theorems/b4f630b4-e0a6-5045-925e-e6c1eb80b933
-- title:
--   Dense P: blocks of in G
-- statement:
--   The Dense P construction uses the blocks of in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L58-L73

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_88.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.blocks_of_inG {a b c d : Matrix (Fin n) (Fin n) ℂ} (h : InG (fromBlocks a b c d)) :
    aᴴ * c = cᴴ * a ∧ aᴴ * d - cᴴ * b = 1 ∧ dᴴ * a - bᴴ * c = 1 ∧ bᴴ * d = dᴴ * b := by sorry
