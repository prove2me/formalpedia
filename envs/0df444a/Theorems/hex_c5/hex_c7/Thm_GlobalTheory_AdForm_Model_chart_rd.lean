-- Prove2me | Theorems.hex_c5.hex_c7.Thm_GlobalTheory_AdForm_Model_chart_rd
-- name    : GlobalTheory.AdForm.Model.chart_rd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:27.889786+00:00
-- url     : https://prove2.me/theorems/c5c7950f-2268-5215-96d6-8e70b752532d
-- title:
--   Model: chart rd
-- statement:
--   The Model construction uses the chart rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L184-L190

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word}

theorem GlobalTheory.AdForm.Model.chart_rd {i : ℕ} {hi : i ≤ D.R.m} (Q : Chart D u i hi) (θ : InfFam D)
    (ψ : (D.mem u).C.cls i → (D.mem u).C.Y i → ℂ) (Ψ) (hΨ : Ψ ∈ AdFun Q.K.lev (embT D))
    (hψ : ∀ c z, ψ (Q.inc c) (Q.eY.symm z) = Ψ (Q.K.y c) z) (y : (D.mem u).C.Y i) (g : GA D (D.sp.X i)) :
    Q.rd θ ψ y g = Ψ ⟨finGL _ (rankN D i hi) g, finGL_mem _ (rankN D i hi) g⟩ (trFr θ _ (rankN D i hi) g (Q.eY y)) := by sorry
