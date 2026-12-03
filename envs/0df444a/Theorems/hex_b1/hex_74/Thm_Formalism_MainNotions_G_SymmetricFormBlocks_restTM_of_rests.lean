-- Prove2me | Theorems.hex_b1.hex_74.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTM_of_rests
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restTM_of_rests
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:24.979964+00:00
-- url     : https://prove2.me/theorems/b1749525-7d48-54cb-a709-bd8156312569
-- title:
--   Symmetric Form Blocks: rest TM of rests
-- statement:
--   The Symmetric Form Blocks construction uses the rest TM of rests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ExponentMatrixFirstDepthEq.lean#L193-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ExponentMatrixFirstDepthEq.lean#L193-L217

import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr
import Definitions.hex_3b.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExponentMatrixFirstDepthEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restTM_of_rests (D : Formalism.BasicNotions.D7) (hM : ∀ XM : flipOneThree.InstM, ModelLatticeRank D XM)
    (hF : RestFree C0 CE1 CE2 X) (hH : RestTMHyp C0 CE1 CE2 X) (hE : RestTMEps C0 CE1 CE2 X 1) :
    RestTM C0 CE1 CE2 X 1 := by sorry
