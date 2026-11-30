-- Prove2me | Theorems.hex_67.hex_6c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_prog_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.prog_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:39.403632+00:00
-- url     : https://prove2.me/theorems/676ce2e3-c759-5ad8-b4a7-71dd46bd0efc
-- title:
--   Symmetric Form Blocks: prog eq
-- statement:
--   The Symmetric Form Blocks construction uses the prog eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ExponentMatrixFirstDepthEq.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ExponentMatrixFirstDepthEq.lean#L100-L106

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.prog_eq {dl : DCl X} (a : Fin X.s → ℕ) (b : SegBlock X.s X.r) {x : Lv C0 CE1 CE2 X}
    (hr : LvlRoom C0 CE1 CE2 X dl x) (hne : ∀ i, (Wl C0 CE1 CE2 X dl (uTop (X.S C0 CE1 CE2) i)).Nonempty) :
    (XMof C0 CE1 CE2 X dl a b x).prog = Fintype.piFinset (Nl C0 CE1 CE2 X dl x) := by sorry
