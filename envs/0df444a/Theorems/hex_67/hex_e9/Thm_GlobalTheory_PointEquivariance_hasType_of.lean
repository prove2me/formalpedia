-- Prove2me | Theorems.hex_67.hex_e9.Thm_GlobalTheory_PointEquivariance_hasType_of
-- name    : GlobalTheory.PointEquivariance.hasType_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:08:56.959837+00:00
-- url     : https://prove2.me/theorems/67e94313-9877-5825-b855-93bb8e7b2834
-- title:
--   Point Equivariance: has Type of
-- statement:
--   The Point Equivariance construction uses the has Type of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L103-L125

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

theorem GlobalTheory.PointEquivariance.hasType_of (hl : lamX I x' = Φ (lamX I x))
    (hz : ∀ N, zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x')) (Φ N) = zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) N)
    (hr : ∀ N, rkK (Φ N) = rkK N) {m : ℕ} (j : Fin m → ℕ) (τ : Fin m → ℝ) (h : HasType I x j τ) :
    HasType I x' j τ := by sorry
