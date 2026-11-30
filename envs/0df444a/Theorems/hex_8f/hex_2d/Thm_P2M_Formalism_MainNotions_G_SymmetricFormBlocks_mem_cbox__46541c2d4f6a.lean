-- Prove2me | Theorems.hex_8f.hex_2d.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_cbox__46541c2d4f6a
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_cbox__46541c2d4f6a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:33:45.467746+00:00
-- url     : https://prove2.me/theorems/8f2d360a-6305-578e-a583-52b081c36829
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks mem cbox  46541c2d4f6a: P2 M Formalism Main Notions G Symmetric Form Blocks mem cbox  46541c2d4f6a
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks mem cbox  46541c2d4f6a construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks mem cbox  46541c2d4f6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DigitsOKOfCompat.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DigitsOKOfCompat.lean#L83-L86

import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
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
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_cbox__46541c2d4f6a {dl : DCl X} {aTop : Fin X.s → ℕ} (ha : aTop ∈ cbox C0 CE1 CE2 X dl) :
    aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA) ∧ Compat C0 CE1 CE2 X dl aTop := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«mem_cbox'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_cbox__46541c2d4f6a
