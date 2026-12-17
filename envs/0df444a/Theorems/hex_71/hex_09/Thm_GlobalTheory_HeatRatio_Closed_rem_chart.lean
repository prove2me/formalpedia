-- Prove2me | Theorems.hex_71.hex_09.Thm_GlobalTheory_HeatRatio_Closed_rem_chart
-- name    : GlobalTheory.HeatRatio.Closed.rem_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:55.161881+00:00
-- url     : https://prove2.me/theorems/7109cfcd-aaa7-506d-85cf-ceabbe3f0e6d
-- title:
--   Closed: rem chart
-- statement:
--   The Closed construction uses the rem chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreRemIndep.lean#L101-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreRemIndep.lean#L101-L139

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRem
import Definitions.hex_76.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocDerKDesc
import Definitions.hex_68.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatOperatorGluedPullbackBundlePower
import Definitions.hex_1c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreRemIndep
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatRatio GlobalTheory.HeatRatio.Closed
open GlobalTheory.KS GlobalTheory.KS.GlueDer
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa) {n : ℕ} {dd : Fin n → Fld Y.H.left} {D : R → R} (h : Heat Y.H Y.q.left Q.P.L dd D)

theorem GlobalTheory.HeatRatio.Closed.rem_chart (hdd : ∀ a, IsField ⊤ (dd a)) (N : ℕ) (β : Q.X) (σ σ' σp σp' : Q.SecB N β) (U : Q.P.A.left.Opens)
    (f g : Γ(Q.P.A.left, U)) (hr : IsRatio Q σ σ' U f) (h₁ : TActs Y h N β σ σp) (h₂ : TActs Y h N β σ' σp')
    (hg : IsRem Q σ' σp σp' U f g) (i : h.J) (W : Q.P.A.left.Opens) (hWU : W ≤ U) (hW : Y.q.left ⁻¹ᵁ W ≤ h.W i)
    {A : Type} [CommRing A] (π : Γ(Y.H.left, Y.q.left ⁻¹ᵁ W) →+* A)
    (hΘ : ∀ a b, π (constFn Y.H.hom _ (h.Θ a b)) = 0) :
    π ((Y.q.left.app W).hom (resG _ hWU g)) - 2 * (N : A) * π (h.d i _ ((Y.q.left.app W).hom (resG _ hWU f))) =
      2 * ∑ a, π (constFn Y.H.hom _ (h.u a)) * π (dd a _ ((Y.q.left.app W).hom (resG _ hWU f))) := by sorry
