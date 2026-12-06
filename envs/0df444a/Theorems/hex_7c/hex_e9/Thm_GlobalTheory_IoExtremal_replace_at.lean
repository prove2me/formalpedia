-- Prove2me | Theorems.hex_7c.hex_e9.Thm_GlobalTheory_IoExtremal_replace_at
-- name    : GlobalTheory.IoExtremal.replace_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:11:55.276917+00:00
-- url     : https://prove2.me/theorems/7ce90fc5-0075-5afe-88c3-b9b2d6111a38
-- title:
--   Io Extremal: replace at
-- statement:
--   The Io Extremal construction uses the replace at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PureTensorOSmul.lean#L368-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PureTensorOSmul.lean#L368-L404

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImageStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslatesStatement
import Definitions.hex_da.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStableStatement
import Definitions.hex_57.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuumStatement
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitutStatement
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhatStatement
import Definitions.hex_5f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLiftStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IoExtremal
variable {D : D7}
open Classical

theorem GlobalTheory.IoExtremal.replace_at {V W : HSp D} {S' : D.what₂.Tau → SPar} {θ : InfFam D} (M : DSModel W S') {c : CoefA V}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ)}
    (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) {io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D W.rank V.rank}
    (hio : IsIoW θ M c ω pt (delta p q ap am) io) (hinj : Function.Injective pt) (τ : D.what₂.Tau)
    (hε : ∀ a, M.ε τ a = decide ((a : ℕ) < p τ)) (χ : Matrix (Fin W.rank) (Fin W.rank) ℂ → ℂ) (κ : Fin W.rank → ℝ)
    (hχ : ∀ t : Fin W.rank → ℝ, χ (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) =
      Complex.exp (((∑ a, κ a * t a : ℝ) : ℂ) * Complex.I))
    (hom : ∀ k ∈ Formalism.REAL.Kset (M.ε τ), ∀ P, ω (1, atTau θ W τ ((M.fr τ)⁻¹ * k * M.fr τ)) (pt P) =
      pt (χ k • sub (Function.update (fun _ => 1) τ (tw (M.ε τ) k)) P))
    (v : ∀ ρ, lowT M ρ) (w : c.W) (hv : ‖((v τ : M.sm τ) : M.H τ)‖ = 1)
    (h : io (PiTensorProduct.tprod ℂ v) w = delta p q ap am) :
    ∃ u : lowT M τ, ‖((u : M.sm τ) : M.H τ)‖ = 1 ∧
      IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (extWt M τ) ((u : M.sm τ) : M.H τ) ∧
      io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w = delta p q ap am := by sorry
