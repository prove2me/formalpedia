-- Prove2me | Theorems.hex_4c.hex_8e.Thm_GlobalTheory_Mem_OneTuple_topRow
-- name    : GlobalTheory.Mem.OneTuple.topRow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:15.948004+00:00
-- url     : https://prove2.me/theorems/4c8ef12c-97e1-5526-8499-dde6c1c4b399
-- title:
--   One Tuple: top Row
-- statement:
--   The One Tuple construction uses the top Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L434-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L434-L458

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_db.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialFrameMapsBoundedStatement
import Definitions.hex_2e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllTInclTTprod
import Definitions.hex_aa.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosIsQuotInt
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerEqThetaKO
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportGroupsCuspFormsWeilDataIsometryStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneTupleRowsCuspFormsIsometricThetaLifts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.OneTuple
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.OneTuple.topRow (hP : GlobalTheory.Published.CuspRapidDecay) {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
    {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (hM : R.IsModels) (t : T) (μ : D.what₂.Tup)
    (eX : D.what₂.Mult μ D.R.m →ₗ[ℂ] LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e)) (J : Set (GA D D.sp.X'))
    (χ : GA D D.sp.X' → ℂ) (hJ : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) ≤ MultT R.θ R.MX J χ) {cX : ℝ}
    (hcX : 0 < cX) (H3 : ∀ x y, ⟪x, y⟫_ℂ = (cX : ℂ) * ipT R.MX (R.νX t) (R.fdX t) (eX y).1 (eX x).1) (dX : R.MX.Vec)
    (hdX : ∀ τ, ‖(dX τ : R.MX.H τ)‖ = 1) {k : ℝ} (hk : 0 < k) (j : ℕ) (hj : j = D.R.m) :
    ∃ κT : GA D D.sp.X' ≃* GA D (D.sp.Y j), Moves D.sp.X' (D.sp.Y j) κT ∧
      ∃ s : ℝ, 0 < s ∧ ∃ row : D.what₂.Mult μ j →ₗ[ℂ] CuspS R.θ (D.sp.Y j),
      (∀ x h, (row x).1 h = (s : ℂ) * (eX (famCast (D.what₂.Mult μ) hj x)).1 (PiTensorProduct.tprod ℂ dX) (κT.symm h)) ∧
      (∀ x y, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y j) k (fun h => star ((row x).1 h) * (row y).1 h) ⟪x, y⟫_ℂ) := by sorry
