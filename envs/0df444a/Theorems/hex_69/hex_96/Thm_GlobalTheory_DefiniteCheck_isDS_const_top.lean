-- Prove2me | Theorems.hex_69.hex_96.Thm_GlobalTheory_DefiniteCheck_isDS_const_top
-- name    : GlobalTheory.DefiniteCheck.isDS_const_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:36.51208+00:00
-- url     : https://prove2.me/theorems/6996ff41-9680-533f-b7f1-44b008b29db4
-- title:
--   Definite Check: is DS const top
-- statement:
--   The Definite Check construction uses the is DS const top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsGoodFamily.lean#L33-L41

import Mathlib
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.S Matrix
open GlobalTheory GlobalTheory.DefiniteCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.DefiniteCheck.isDS_const_top {n : ℕ} {s : Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : IsDS (fun _ => s) lam σ) :
    IsKTypeOf (fun _ => s) σ (Formalism.QuantumDeterminants.lowK (fun _ => s) lam) ⊤ := by sorry
