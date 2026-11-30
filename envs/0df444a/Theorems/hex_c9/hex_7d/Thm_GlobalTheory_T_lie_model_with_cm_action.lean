-- Prove2me | Theorems.hex_c9.hex_7d.Thm_GlobalTheory_T_lie_model_with_cm_action
-- name    : GlobalTheory.T.lie_model_with_cm_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:17:08.66179+00:00
-- url     : https://prove2.me/theorems/c97d58ea-0386-5e69-86ac-e87a3cf9a2f8
-- title:
--   T: lie model with cm action
-- statement:
--   The T construction uses the lie model with cm action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelWithCmActionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelWithCmActionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ce.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelWithCmAction
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_23.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelWithCmActionStatement
import Theorems.hex_f1.hex_97.Thm_GlobalTheory_CompanionTheory_Relay_lie_model_with_cm_action
import Theorems.hex_9a.hex_02.Thm_PositivityTheory_Xgf_lie_model_with_cm_action

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_model_with_cm_action : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (P : (FU.Di i).La →+ (Fin g → ℂ)), IsPeriod (FU.Di i) ty P → ∃ (M : LieModel Xo.univ.t.G (FU.u i P) (Fin g → ℂ)) (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)), M.IsActOf Xo.univ.t.act.act ρ ∧ (∀ a w, ρ a w = fun k => ty k (a : E) * w k) ∧ (∀ w, IsDerivAt0 (fun z => (FU.ex i P z).left) w (M.pt w).left) ∧ ∀ τ w, HT.eigProj ρ τ w = tyPart ty τ w := by sorry
