-- Prove2me | Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ExportSeries_HarmInj_val_delta
-- name    : GlobalTheory.ExportSeries.HarmInj.val_delta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:48:05.920458+00:00
-- url     : https://prove2.me/theorems/aa5e4bad-a0b2-552d-8fd5-68a2da4d3ec9
-- title:
--   Harm Inj: val delta
-- statement:
--   The Harm Inj construction uses the val delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L280-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L280-L295

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.ExportSeries.HarmInj.val_delta {D : D7} {m n : ℕ} (w : Weight D n) (hG : w.Good) (hm : ∀ τ, w.p τ + w.q τ ≤ m) (y : GLR D n)
    (h0 : ∀ τ (a b : Fin n), b < a → (y τ).val a b = 0) (h1 : ∀ τ a, (y τ).val a a = 1)
    (h0' : ∀ τ (a b : Fin n), b < a → ((y τ)⁻¹).val a b = 0) (h1' : ∀ τ a, ((y τ)⁻¹).val a a = 1) :
    MvPolynomial.aeval (fockPt w.p y) (w.delta m) = ∏ τ, ∏ i ∈ Finset.range (w.q τ),
      revSign (i + 1) ^ (w.am τ i - if i + 1 < w.q τ then w.am τ (i + 1) else 0) := by sorry
