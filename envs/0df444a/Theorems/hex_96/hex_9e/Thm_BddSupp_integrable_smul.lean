-- Prove2me | Theorems.hex_96.hex_9e.Thm_BddSupp_integrable_smul
-- name    : BddSupp.integrable_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:08.598429+00:00
-- url     : https://prove2.me/theorems/969e2f61-7215-588e-808b-0c70af3fb3c2
-- title:
--   Bdd Supp: integrable smul
-- statement:
--   The Bdd Supp construction uses the integrable smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5098-L5110
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5098-L5110

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.integrable_smul (hf : BddSupp f M ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} {s : Set ℂ} (hsm : MeasurableSet s) (hgi : IntegrableOn g s)
    (hs : closedBall 0 ρ ⊆ s) : Integrable (fun η => f η • g η) := by sorry
