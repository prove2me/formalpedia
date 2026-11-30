-- Prove2me | Theorems.hex_bf.hex_c8.Thm_PositivityTheory_UnitaryDecomposition_Com_th_mul
-- name    : PositivityTheory.UnitaryDecomposition.Com.th_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:33.588028+00:00
-- url     : https://prove2.me/theorems/bfc8ddd2-8e1f-4343-99f6-af7c572c64bd
-- title:
--   Com: th mul
-- statement:
--   The Com construction uses the th mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L16-L21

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

theorem PositivityTheory.UnitaryDecomposition.Com.th_mul (hE : GlRel E) (hq : ∀ u v, qdet E u v = (∏ j, (u + m j)) • v) {Y : Fin (N + 1) → V} {κ : ℂ}
    (hY : EE E Y = κ • Y) (u : ℂ) : (u - N + κ) • Th E u Y = (∏ j, (u + m j)) • Y := by sorry
