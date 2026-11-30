-- Prove2me | Theorems.hex_7d.hex_71.Thm_GlobalTheory_PointEquivariance_step_eq
-- name    : GlobalTheory.PointEquivariance.step_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:08:50.931274+00:00
-- url     : https://prove2.me/theorems/7d71965d-269d-5c9e-9b24-d35cb2877cdd
-- title:
--   Point Equivariance: step eq
-- statement:
--   The Point Equivariance construction uses the step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L89-L101

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable (I : AutInst) (x x' : I.GA)
  (Φ : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E))

theorem GlobalTheory.PointEquivariance.step_eq (hl : lamX I x' = Φ (lamX I x))
    (hz : ∀ N, zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x')) (Φ N) = zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) N)
    (hr : ∀ N, rkK (Φ N) = rkK N) (t : ℝ) :
    stepLe I x' t = Φ (stepLe I x t) ∧ stepLt I x' t = Φ (stepLt I x t) := by sorry
