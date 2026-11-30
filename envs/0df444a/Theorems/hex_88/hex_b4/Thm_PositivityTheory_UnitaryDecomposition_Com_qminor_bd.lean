-- Prove2me | Theorems.hex_88.hex_b4.Thm_PositivityTheory_UnitaryDecomposition_Com_qminor_bd
-- name    : PositivityTheory.UnitaryDecomposition.Com.qminor_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:14.024977+00:00
-- url     : https://prove2.me/theorems/88b4e75a-8cc6-4ae0-a9d5-78b9a38ae944
-- title:
--   Com: qminor bd
-- statement:
--   The Com construction uses the qminor bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L133-L148

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.UnitaryDecomposition.Com.qminor_bd {t : ℕ} {v : V} {M R : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hW : ∀ W : List (Fin n × Fin n), W.length ≤ t → ‖(W.map fun p => E p.1 p.2).prod v‖ ≤ M ^ W.length * ‖v‖)
    (a b : Fin t → Fin n) (u : ℂ) (hu : ∀ k : Fin t, ‖u - (k : ℂ)‖ ≤ R) :
    ‖qminor E a b u v‖ ≤ t.factorial * ((R + M) ^ t * ‖v‖) := by sorry
