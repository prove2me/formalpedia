-- Prove2me | Theorems.hex_6a.hex_50.Thm_GlobalTheory_Core_Rk_Top_Model_period_zero
-- name    : GlobalTheory.Core.Rk.Top.Model.period_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:09.56034+00:00
-- url     : https://prove2.me/theorems/6a50f148-619c-5708-b59b-a2a475d5ab23
-- title:
--   Model: period zero
-- statement:
--   The Model construction uses the period zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L123-L135

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Forms
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top GlobalTheory.Core.Rk.Top.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.Core.Rk.Top.Model.period_zero {K : ClsPTied u} (V : ValPTied u K) {S : D.what₂.Tau → SPar} (θ) (M : DSModel D.sp.X' S)
    (j : SmT M →ₗ[ℂ] (FrP D → ℂ)) (J : Set (GA D D.sp.X')) (χ : GA D D.sp.X' → ℂ)
    (hχ : ∀ U : Subgroup (GA D D.sp.X'), IsOpen (U : Set (GA D D.sp.X')) → ∃ k ∈ U, k ∈ GfC D.sp.X' ∧ k ∈ J ∧ χ k ≠ 1)
    (eT : (D.mem u).P.Mt → MultT θ M J χ) (hf : TopFormula V M j fun F => (eT F).1) (F c v) :
    (D.mem u).P.period (V.eW.symm (by classical exact Pi.single c (j v))) F = 0 := by sorry
