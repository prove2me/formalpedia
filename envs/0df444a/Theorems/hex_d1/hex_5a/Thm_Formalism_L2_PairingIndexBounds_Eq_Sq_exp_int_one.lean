-- Prove2me | Theorems.hex_d1.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_exp_int_one
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.exp_int_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:31.612863+00:00
-- url     : https://prove2.me/theorems/d15a958d-bcdc-505a-b56f-f0a0469f0223
-- title:
--   Sq: exp int one
-- statement:
--   The Sq construction uses the exp int one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L142-L144

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.exp_int_one (m : ℤ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) = 1 := by sorry
