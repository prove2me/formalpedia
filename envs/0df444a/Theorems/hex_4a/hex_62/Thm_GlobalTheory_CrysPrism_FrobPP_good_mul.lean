-- Prove2me | Theorems.hex_4a.hex_62.Thm_GlobalTheory_CrysPrism_FrobPP_good_mul
-- name    : GlobalTheory.CrysPrism.FrobPP.good_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:33.037787+00:00
-- url     : https://prove2.me/theorems/4a623616-4c2b-5b23-90d6-86baa9661c9e
-- title:
--   Frob PP: good mul
-- statement:
--   The Frob PP construction uses the good mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemPPSetCongr.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemPPSetCongr.lean#L92-L100

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamiliesStatement
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffFamilyFrobeniusCongrPowStatement
import Definitions.hex_37.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformizerFamilyFrobeniusCongrPowStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPowStatement
import Definitions.hex_69.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPowStatement
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerFamilySingleEqMulStatement
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBoxStatement
import Definitions.hex_c6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBoxStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeriesStatement
import Definitions.hex_75.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCongrOfFiniteOfLocalDividedPowerStatement
import Definitions.hex_f0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPreservesLadicDecayDividedPowerStatement
import Definitions.hex_69.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
open GlobalTheory.CrysPrism.FrobPP
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O)
variable {φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧}

theorem GlobalTheory.CrysPrism.FrobPP.good_mul {x y : ZMod a → K⟦X⟧⟦X⟧} (hx : x ∈ GoodSet t e φ₂) (hy : y ∈ GoodSet t e φ₂) :
    x * y ∈ GoodSet t e φ₂ := by sorry
