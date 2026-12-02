-- Prove2me | Theorems.hex_a9.hex_db.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_bePhi_add_left
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.bePhi_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:14:28.167151+00:00
-- url     : https://prove2.me/theorems/a9db0c17-c55c-51ab-92fb-31500bc53dac
-- title:
--   Symmetric Form Blocks: be Phi add left
-- statement:
--   The Symmetric Form Blocks construction uses the be Phi add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiAddLeft.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiAddLeft.lean#L38-L41

import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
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
open MvPolynomial Finset Formalism.GM.ProjS
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.bePhi_add_left (j : Fin G.T.t → ℕ) (jp : ℕ) (u u' v : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]) :
    bePhi p (r := r) G j jp (u + u') v = bePhi p (r := r) G j jp u v + bePhi p (r := r) G j jp u' v := by sorry
