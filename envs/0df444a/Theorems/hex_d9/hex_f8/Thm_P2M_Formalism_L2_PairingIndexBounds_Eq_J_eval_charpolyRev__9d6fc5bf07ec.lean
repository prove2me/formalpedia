-- Prove2me | Theorems.hex_d9.hex_f8.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_J_eval_charpolyRev__9d6fc5bf07ec
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_J_eval_charpolyRev__9d6fc5bf07ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:27.181862+00:00
-- url     : https://prove2.me/theorems/d9f8359f-5c05-5400-869a-a388986b7c65
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq J eval charpoly Rev  9d6fc5bf07ec: P2 M Formalism L2 Pairing Index Bounds Eq J eval charpoly Rev  9d6fc5bf07ec
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq J eval charpoly Rev  9d6fc5bf07ec construction uses the P2 M Formalism L2 Pairing Index Bounds Eq J eval charpoly Rev  9d6fc5bf07ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/NormOne.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/NormOne.lean#L55-L61

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
variable {E : Type} [Field E] [CharZero E] [StarRing E]

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_J_eval_charpolyRev__9d6fc5bf07ec {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (z : E) :
    M.charpolyRev.eval z = (1 - z • M).det := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«J».«eval_charpolyRev'» := P2M_Formalism_L2_PairingIndexBounds_Eq_J_eval_charpolyRev__9d6fc5bf07ec
