-- Prove2me | Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
-- name    : GlobalTheory.ZH.PowSec.exists_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:37:47.235077+00:00
-- url     : https://prove2.me/theorems/4e307b86-021e-5e42-8f98-5270028c4074
-- title:
--   Pow Sec: exists local
-- statement:
--   The Pow Sec construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionsPowLineBundleFromLocalBasis.lean#L104-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionsPowLineBundleFromLocalBasis.lean#L104-L227

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}

theorem GlobalTheory.ZH.PowSec.exists_local [ArithBase o Ω] (hS : S.Over₀ M U₀) {W : M.Z.Opens} (hW : (W : Set M.Z).Nonempty)
    {O : LB (Q.G.hom ⁻¹ᵁ W).toScheme} {τ : S.J → O.Sec} (hO : O.IsLB) (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤)
    {b : S.J → S.J → Ω}
    (hp : ∀ (a : Q.L.L.ι) (k : O.ι) (K : Type) [Field K] (β : Ω →+* K) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme),
      (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = spMap β ≫ M.pt → ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ⁻¹ᵁ Q.L.L.U a →
      ⊤ ≤ h ⁻¹ᵁ O.U k → ∃ v, Ratio Q (Q.G.hom ⁻¹ᵁ W).ι τ b a k K h v)
    (hA : ∀ z ∈ W, (∀ i, b i ⬝ᵥ S.ev 0 ∈ M.O z) ∧ ∃ i, b i ⬝ᵥ S.ev 0 ≠ 0 ∧ (b i ⬝ᵥ S.ev 0)⁻¹ ∈ M.O z)
    (a : Q.L.L.ι) (k : O.ι) :
    ∃ u : Γ((Q.G.hom ⁻¹ᵁ W).toScheme, LB.wchart Q.L.L (fun _ : Fin 1 => (Q.G.hom ⁻¹ᵁ W).ι) (fun _ => a) ⊓ O.U k)ˣ,
      ∀ (K : Type) [Field K] (β : Ω →+* K) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme),
      (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = spMap β ≫ M.pt → ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ⁻¹ᵁ Q.L.L.U a →
      ⊤ ≤ h ⁻¹ᵁ O.U k → Ratio Q (Q.G.hom ⁻¹ᵁ W).ι τ b a k K h (valF h _ u.val) := by sorry
