-- Prove2me | Theorems.hex_7a.hex_cc.Thm_GlobalTheory_PointEquivariance_fcoord_rat
-- name    : GlobalTheory.PointEquivariance.fcoord_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:07:52.319736+00:00
-- url     : https://prove2.me/theorems/7accab90-e6d6-5315-b3cc-399488f50ae0
-- title:
--   Point Equivariance: fcoord rat
-- statement:
--   The Point Equivariance construction uses the fcoord rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L247-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L247-L263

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
variable (I : AutInst) (x a : I.GA) (γ : GL (Fin I.n) I.E)

theorem GlobalTheory.PointEquivariance.fcoord_rat
    (h : ∀ v, uMat (a.1 v) = (I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
    (w : InfinitePlace I.E) (y : Fin I.n → I.E) :
    Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I (a * x)) w ((γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y) =
      Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I x) w y := by sorry
