-- Prove2me | Theorems.hex_6f.hex_d9.Thm_GlobalTheory_ExportSeries_fockGL_mem_harmLat
-- name    : GlobalTheory.ExportSeries.fockGL_mem_harmLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:30.632523+00:00
-- url     : https://prove2.me/theorems/6fd9658e-15f2-5ba1-bf80-35b81d671a2a
-- title:
--   Export Series: fock GL mem harm Lat
-- statement:
--   The Export Series construction uses the fock GL mem harm Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L215-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L215-L223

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

theorem GlobalTheory.ExportSeries.fockGL_mem_harmLat (hemb : ∀ τ, σ.comp (emb τ) = tauE D τ) (w : Weight D n) (B : GLR D n) (γ : GL (Fin n) D.host.E)
    {M M' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (hM : ∀ x, x ∈ M' ↔ (γ⁻¹).val *ᵥ x ∈ M)
    {P : PolF D m n} (h : P ∈ harmLat σ emb O m w B M) :
    fockGL m w B (embGL (tauE D) γ) P ∈ harmLat σ emb O m w B M' := by sorry
