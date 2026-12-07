-- Prove2me | Theorems.hex_b8.hex_8d.Thm_GlobalTheory_KJAvg_integrable_avg_term
-- name    : GlobalTheory.KJAvg.integrable_avg_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:51.820642+00:00
-- url     : https://prove2.me/theorems/b88dd0b8-e623-5b23-ac87-b373b628129c
-- title:
--   KJAvg: integrable avg term
-- statement:
--   The KJAvg construction uses the integrable avg term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MvZOneEqMapUnivSubst.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MvZOneEqMapUnivSubst.lean#L66-L86

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweSpanFamiliesOfPlacesStatement
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJAvg
variable {ι : Type} [Fintype ι] {a : ℕ} {K : Type} [Group K] [TopologicalSpace K]
  {r : K → ι → Matrix (Fin a) (Fin a) ℂ}

theorem GlobalTheory.KJAvg.integrable_avg_term [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (hr : OntoUni r) (p : MvPolynomial (ι × Fin a × Fin a) ℂ) (y : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a) :
    Integrable (fun k => eval (fun w => r k⁻¹ w.1 w.2.1 w.2.2) p * evalAt (fun τ => r k τ * y τ) F) ν := by sorry
