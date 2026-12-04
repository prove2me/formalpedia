-- Prove2me | Theorems.hex_8a.hex_fa.Thm_UpperTheory_Lit_Cusp_flagN_eq_NW
-- name    : UpperTheory.Lit.Cusp.flagN_eq_NW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:27:47.45132+00:00
-- url     : https://prove2.me/theorems/8afabb2c-2418-5824-bc46-4b4030acc6c6
-- title:
--   Cusp: flag N eq NW
-- statement:
--   The Cusp construction uses the flag N eq NW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FlagNW.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FlagNW.lean#L21-L54

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_83.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FlagNW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd UpperTheory.Lit.Cusp
open GlobalTheory.Dec (IsHaarSub IsIsoC NW IsSqIntIrr)
open scoped Topology InnerProductSpace

theorem UpperTheory.Lit.Cusp.flagN_eq_NW :
    ∀ (n : ℕ) (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)), IsIsoC ε W →
      IsIsoFlag ε ![Module.finrank ℂ W] ![⊥, W] ∧ 1 ≤ Module.finrank ℂ W ∧ flagN ε ![⊥, W] = NW ε W ∧
        ∃ S : Subgroup (UJ ε), (S : Set (UJ ε)) = NW ε W := by sorry
