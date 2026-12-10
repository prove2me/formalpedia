-- Prove2me | Theorems.hex_a6.hex_94.Thm_PositivityTheory_Rg_Rs_PrSt_exists_adj
-- name    : PositivityTheory.Rg.Rs.PrSt.exists_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:11:28.719902+00:00
-- url     : https://prove2.me/theorems/a694f344-5468-5196-9caa-792db89c9d33
-- title:
--   Pr St: exists adj
-- statement:
--   The Pr St construction uses the exists adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/IsStableSquareIntegrableForms.lean#L108-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/IsStableSquareIntegrableForms.lean#L108-L133

import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_37.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothing
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrSt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
open GlobalTheory.CapOrth
variable {μ : Measure (GA E N)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {W : Submodule ℂ (Sm E N)}
  (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) μ φ.1)

theorem PositivityTheory.Rg.Rs.PrSt.exists_adj (hW : IsStable W) (hA : ∀ φ ∈ W, IsAutForm φ) (o : Op E N) :
    ∃ B : Module.End ℂ (Sm E N), (∀ U : Submodule ℂ (Sm E N), IsStable U → ∀ u ∈ U, B u ∈ U) ∧
      ∀ φ ∈ W, ∀ ψ ∈ W, inner ℂ (cls h (act o φ)) (cls h ψ) = inner ℂ (cls h φ) (cls h (B ψ)) := by sorry
