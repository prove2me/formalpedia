-- Prove2me | Theorems.hex_77.hex_19.Thm_GlobalTheory_FockLetters_exists_letters_harm_mem_HHa
-- name    : GlobalTheory.FockLetters.exists_letters_harm_mem_HHa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:48:26.385928+00:00
-- url     : https://prove2.me/theorems/771957e6-cb0c-525d-bf68-83cdcea844ac
-- title:
--   Fock Letters: exists letters harm mem HHa
-- statement:
--   The Fock Letters construction uses the exists letters harm mem HHa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLettersHarmMemHHa.lean#L128-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLettersHarmMemHHa.lean#L128-L150

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_49.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TauPsiApply
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockDeltaBasePolynomialStatement
import Definitions.hex_48.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockActionBasePolynomialStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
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
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FockLetters

theorem GlobalTheory.FockLetters.exists_letters_harm_mem_HHa : ∀ (D : D7) (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (m n : ℕ) (w : Weight D n)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ), w.Good → WtIs Dw w a → m = Dw.p + Dw.q →
    (∀ τ : D.host.E →+* ℂ, InPsi H τ ↔ ∃ ρ, τ = tauE D ρ) → ∃ lt : LtN Dw n ≃ FVar D m n, IsLetters Dw lt ∧
      ∀ P ∈ harm m w 1, MvPolynomial.rename lt.symm P ∈
        HHa Dw.mult n ℂ ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) := by sorry
