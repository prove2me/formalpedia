-- Prove2me | Theorems.hex_bf.hex_10.Thm_GlobalTheory_AvgJet_dual_eq_sum_evalAt
-- name    : GlobalTheory.AvgJet.dual_eq_sum_evalAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:35:39.740483+00:00
-- url     : https://prove2.me/theorems/bf109514-44eb-572a-9a99-bdd5ed95689f
-- title:
--   Avg Jet: dual eq sum eval At
-- statement:
--   The Avg Jet construction uses the dual eq sum eval At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryAverageFockPolynomialJetFunctional.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryAverageFockPolynomialJetFunctional.lean#L23-L41

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
import Definitions.hex_22.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
import Definitions.hex_13.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryAverageFockPolynomialJetFunctional
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV MeasureTheory
open scoped Matrix
noncomputable section
open MvPolynomial GlobalTheory.KJInf
open GlobalTheory GlobalTheory.AvgJet
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.AvgJet.dual_eq_sum_evalAt {a : ℕ} (V : Submodule ℂ (PY ι a)) [FiniteDimensional ℂ V]
    (hsep : ∀ F : PY ι a, (∀ y, IsInv y → evalAt y F = 0) → F = 0) (Λ : Module.Dual ℂ V) :
    ∃ (S : Finset {y : ι → Matrix (Fin a) (Fin a) ℂ // IsInv y}) (c : {y : ι → Matrix (Fin a) (Fin a) ℂ // IsInv y} → ℂ),
      ∀ v : V, Λ v = ∑ y ∈ S, c y * evalAt y.1 (v : PY ι a) := by sorry
