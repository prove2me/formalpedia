-- Prove2me | Theorems.hex_56.hex_55.Thm_GlobalTheory_CxForm_dbarAt_local_calculus
-- name    : GlobalTheory.CxForm.dbarAt_local_calculus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:56.716302+00:00
-- url     : https://prove2.me/theorems/56551758-4674-52f4-ba1d-a8f46b5b4761
-- title:
--   Cx Form: dbar At local calculus
-- statement:
--   The Cx Form construction uses the dbar At local calculus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarOperatorLocalCalculusComplexForms.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarOperatorLocalCalculusComplexForms.lean#L14-L32

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_01.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.dbarAt_local_calculus : ∀ (n : ℕ) (v : V n),
    (∀ α β : V n → Alt n, α =ᶠ[𝓝 v] β → dbarAt α v = dbarAt β v) ∧
    (∀ (J : Type) (s : Finset J) (α : J → V n → Alt n),
      (∀ j ∈ s, ∀ S, DifferentiableAt ℝ (fun x => (bas n).repr (α j x) S) v) →
      dbarAt (fun x => ∑ j ∈ s, α j x) v = ∑ j ∈ s, dbarAt (α j) v) ∧
    (∀ (c : ℂ) (α : V n → Alt n), (∀ S, DifferentiableAt ℝ (fun x => (bas n).repr (α x) S) v) →
      dbarAt (fun x => c • α x) v = c • dbarAt α v) ∧
    (∀ γ : Alt n, dbarAt (fun _ => γ) v = 0) ∧
    (∀ (w : V n → Ev n) (β : V n → Alt n),
      (∀ S, DifferentiableAt ℝ (fun x => (bas n).repr ((w x : Alt n)) S) v) →
      (∀ S, DifferentiableAt ℝ (fun x => (bas n).repr (β x) S) v) →
      dbarAt (fun x => (w x : Alt n) * β x) v =
        dbarAt (fun x => (w x : Alt n)) v * β v + (w v : Alt n) * dbarAt β v) := by sorry
