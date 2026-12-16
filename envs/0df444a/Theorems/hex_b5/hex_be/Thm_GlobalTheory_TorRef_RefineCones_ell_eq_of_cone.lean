-- Prove2me | Theorems.hex_b5.hex_be.Thm_GlobalTheory_TorRef_RefineCones_ell_eq_of_cone
-- name    : GlobalTheory.TorRef.RefineCones.ell_eq_of_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:24.077051+00:00
-- url     : https://prove2.me/theorems/b5bea2d3-22fc-5b0d-a16b-91b85714a119
-- title:
--   Refine Cones: ell eq of cone
-- statement:
--   The Refine Cones construction uses the ell eq of cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L30-L46

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_0a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEqMonomialBoundaryFormStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEqStatement
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGeneratedStatement
import Definitions.hex_20.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConesOfPhiDivisor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.RefineCones

theorem GlobalTheory.TorRef.RefineCones.ell_eq_of_cone {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {φ : InvFun (𝓞 E)}
    {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] {m : ℕ}
    {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCone H.bar φ γ) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    {be : LinearMap.BilinForm ℤ X} (hbe : toReal be = ∑ i, c i • toReal (γ i)) {N' : ℕ}
    {ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (hℓ : ∀ i, (ℓ (γ i) : ℝ) = N' * φ.evalZ (γ i)) :
    (ℓ be : ℝ) = N' * φ.evalZ be := by sorry
