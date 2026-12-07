-- Prove2me | Theorems.hex_72.hex_a9.Thm_GlobalTheory_Mem_OneTuple_levelRow
-- name    : GlobalTheory.Mem.OneTuple.levelRow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:21.643942+00:00
-- url     : https://prove2.me/theorems/72a9e003-8a70-5533-8909-d1bf84d72f63
-- title:
--   One Tuple: level Row
-- statement:
--   The One Tuple construction uses the level Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L149-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneTupleRowsCuspFormsIsometricThetaLifts.lean#L149-L188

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
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {D : D7}

theorem GlobalTheory.Mem.OneTuple.levelRow (hP : GlobalTheory.Published.CuspRapidDecay) {θ : InfF D} (hθ : IsInfFam θ) {V V' : HSp D} {κ : GA D V ≃* GA D V'}
    (hκ : Moves V V' κ) (hV' : V'.SigOK) {S : D.what₂.Tau → SPar} (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ)
    {ν : Measure (GA D V)} {𝓕 : Set (GA D V)} (hq : IsQuot V ν 𝓕) {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (e : N →ₗ[ℂ] MultT θ M J χ) {c : ℝ} (hc : 0 < c) (hip : ∀ x y, ⟪x, y⟫_ℂ = (c : ℂ) * ipT M ν 𝓕 (e y).1 (e x).1)
    (d : M.Vec) (hd : ∀ τ, ‖(d τ : M.H τ)‖ = 1) {kq : ℝ} (hkq : 0 < kq) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ^ 2 * (kq / r) = c ∧ ∃ row : N →ₗ[ℂ] CuspS θ V',
      (∀ x h, (row x).1 h = (s : ℂ) * (e x).1 (PiTensorProduct.tprod ℂ d) (κ.symm h)) ∧
      (∀ x y, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' kq (fun h => star ((row x).1 h) * (row y).1 h) ⟪x, y⟫_ℂ) ∧
      ∀ X ∈ MultT θ M J χ, ∀ (v : SmT M) (x : N),
        GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt V' r (fun h => star (X v (κ.symm h)) * (e x).1 (PiTensorProduct.tprod ℂ d) (κ.symm h))
          (ipT M ν 𝓕 (e x).1 X * star (ellT M (fun τ => (d τ : M.H τ)) (inclT M v))) := by sorry
