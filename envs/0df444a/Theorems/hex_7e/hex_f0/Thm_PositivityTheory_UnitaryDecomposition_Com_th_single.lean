-- Prove2me | Theorems.hex_7e.hex_f0.Thm_PositivityTheory_UnitaryDecomposition_Com_th_single
-- name    : PositivityTheory.UnitaryDecomposition.Com.th_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:25.263455+00:00
-- url     : https://prove2.me/theorems/7ef0a93c-d48d-5ff5-8082-82c8827c06ca
-- title:
--   Com: th single
-- statement:
--   The Com construction uses the th single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L64-L66

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}

theorem PositivityTheory.UnitaryDecomposition.Com.th_single (u : ℂ) (l c : Fin (N + 1)) (v : V) :
    Th E u (Pi.single l v) c = ((-1 : ℂ) ^ ((l : ℕ) + (c : ℕ))) • qminor E l.succAbove c.succAbove u v := by sorry
