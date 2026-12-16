-- Prove2me | Theorems.hex_97.hex_b8.Thm_GlobalTheory_FlagEmb_EigSpread_lift_frame
-- name    : GlobalTheory.FlagEmb.EigSpread.lift_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:46.307487+00:00
-- url     : https://prove2.me/theorems/97b8f7d6-1340-568d-bb47-11cb2dfcd1e6
-- title:
--   Eig Spread: lift frame
-- statement:
--   The Eig Spread construction uses the lift frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineEigenframeNearImage.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineEigenframeNearImage.lean#L123-L138

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasisStatement
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open ReciprocityTheory.ChartRestriction.G.PullbackSections (IsEigV)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.EigSpread
variable {K O ι : Type} [Field K] [CommRing O] [Fintype ι] {χ : ι → O →+* K}
  {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M] {ρ : O →+* Module.End R M}
  {k N : Type} [Field k] [Algebra K k] [AddCommGroup N] [Module k N] {ρ' : O →+* Module.End k N}
  {φ : R →+* k} (f : M →ₛₗ[φ] N)

theorem GlobalTheory.FlagEmb.EigSpread.lift_frame (hs : Splits χ) (hφ : ∀ y, φ (algebraMap K R y) = algebraMap K k y)
    (hρ : ∀ a m, f (ρ a m) = ρ' a (f m)) (hk : ∀ y : k, ∃ r s, φ s ≠ 0 ∧ φ s * y = φ r) {n : ℕ}
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin n) k N) (hb : ∀ i, f (b i) = b' i) {m : ι → ℕ}
    (w : (Σ τ, Fin (m τ)) → N) (hw : ∀ z, IsEigV ρ' (χ z.1) (w z))
    (hw' : ∀ τ y, IsEigV ρ' (χ τ) y → ∃! a : Fin (m τ) → k, ∑ i, a i • w ⟨τ, i⟩ = y) :
    ∃ (en : Fin n ≃ Σ τ, Fin (m τ)) (u : (Σ τ, Fin (m τ)) → M), (∀ z, IsEigV ρ (χ z.1) (u z)) ∧
      φ (b.det fun i => u (en i)) ≠ 0 := by sorry
