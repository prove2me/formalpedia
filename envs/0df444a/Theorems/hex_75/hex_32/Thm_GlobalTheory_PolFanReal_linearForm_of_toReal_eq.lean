-- Prove2me | Theorems.hex_75.hex_32.Thm_GlobalTheory_PolFanReal_linearForm_of_toReal_eq
-- name    : GlobalTheory.PolFanReal.linearForm_of_toReal_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:41:49.392481+00:00
-- url     : https://prove2.me/theorems/7532aa94-70d0-57cd-8a7c-b7750dc39dce
-- title:
--   Pol Fan Real: linear Form of to Real eq
-- statement:
--   The Pol Fan Real construction uses the linear Form of to Real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearFormRealCombination.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearFormRealCombination.lean#L27-L54

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombination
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFanReal

theorem GlobalTheory.PolFanReal.linearForm_of_toReal_eq : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (m : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ) (be : LinearMap.BilinForm ℤ X),
    GlobalTheory.PolFan.toReal be = ∑ i, c i • GlobalTheory.PolFan.toReal (γ i) → ((ℓ be : ℤ) : ℝ) = ∑ i, c i * (ℓ (γ i) : ℝ) := by sorry
