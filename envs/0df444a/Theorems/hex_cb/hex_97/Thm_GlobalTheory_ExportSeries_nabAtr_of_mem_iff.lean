-- Prove2me | Theorems.hex_cb.hex_97.Thm_GlobalTheory_ExportSeries_nabAtr_of_mem_iff
-- name    : GlobalTheory.ExportSeries.nabAtr_of_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:00.173647+00:00
-- url     : https://prove2.me/theorems/cb97b8e4-5cdd-58f1-822a-f711a93b66a9
-- title:
--   Export Series: nab Atr of mem iff
-- statement:
--   The Export Series construction uses the nab Atr of mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L184-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L184-L199

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
variable {K : Type} [Field K] (σ : K →+* ℂ)
variable [NumberField K] (emb : D.what₂.Tau → (D.host.E →+* K)) (O : Subring ℂ)
variable {σ emb O}

theorem GlobalTheory.ExportSeries.nabAtr_of_mem_iff (lam : D.what₂.Tau → DomWeight n) (γ : GL (Fin n) D.host.E)
    {M M' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (hM : ∀ x, x ∈ M' ↔ (γ⁻¹).val *ᵥ x ∈ M) :
    nabAtr emb lam M' = (nabAtr emb lam M).map ((rhoVr emb lam γ).restrictScalars (𝓞 K)) := by sorry
