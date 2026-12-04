-- Prove2me | Theorems.hex_ce.hex_6c.Thm_GlobalTheory_ExportSeries_harmFn_fockGL
-- name    : GlobalTheory.ExportSeries.harmFn_fockGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:17:35.206968+00:00
-- url     : https://prove2.me/theorems/ce6c48c9-d117-5af3-ac5b-b052ccdb4be6
-- title:
--   Export Series: harm Fn fock GL
-- statement:
--   The Export Series construction uses the harm Fn fock GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TranslateMemCoefLatFn.lean#L119-L127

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

theorem GlobalTheory.ExportSeries.harmFn_fockGL (w : Weight D n) (B u x : GLR D n) (P : PolF D m n) :
    harmFn m w B (fockGL m w B u P) x = harmFn m w B P (u⁻¹ * x) := by sorry
