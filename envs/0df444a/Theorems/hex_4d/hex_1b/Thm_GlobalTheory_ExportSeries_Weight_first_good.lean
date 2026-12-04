-- Prove2me | Theorems.hex_4d.hex_1b.Thm_GlobalTheory_ExportSeries_Weight_first_good
-- name    : GlobalTheory.ExportSeries.Weight.first_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:19:35.714158+00:00
-- url     : https://prove2.me/theorems/4d1b6d3d-b4b2-55f0-aff5-7c0acc388f72
-- title:
--   Weight: first good
-- statement:
--   The Weight construction uses the first good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L238-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L238-L244

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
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

theorem GlobalTheory.ExportSeries.Weight.first_good {p q : D.what₂.Tau → ℕ} (c : D.what₂.Tau → ℤ) (hp : ∀ τ, 0 < p τ) (h : ∀ τ, p τ + q τ ≤ n) :
    (Weight.first D n p q c).Good := by sorry
