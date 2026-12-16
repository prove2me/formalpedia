-- Prove2me | Theorems.hex_a2.hex_b6.Thm_GlobalTheory_T_cone_linear_form_nonneg
-- name    : GlobalTheory.T.cone_linear_form_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:43:40.733839+00:00
-- url     : https://prove2.me/theorems/a2b6bde2-d5d7-56ad-868c-6aafa1fe0cd8
-- title:
--   T: cone linear form nonneg
-- statement:
--   The T construction uses the cone linear form nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormNonnegStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormNonnegStatement.lean#L8-L9

import Mathlib
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormNonneg
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_4c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormNonnegStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_linear_form_nonneg : ∀ (g : ℕ) (φs : InvFun ℤ) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X], IsPolFan id g φs → Module.finrank ℤ X ≤ g → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCone id φs γ → ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, ∀ be : LinearMap.BilinForm ℤ X, (∀ y z, be y z = be z y) → ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → toReal be = ∑ i, c i • toReal (γ i) → 0 ≤ ℓ be ∧ (ℓ be : ℝ) = φs.evalZ be := by sorry
