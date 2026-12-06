-- Prove2me | Theorems.hex_9b.hex_f7.Thm_Formalism_L2_SG_Pf_CarrierT_carrier_input_exists_repaired
-- name    : Formalism.L2.SG.Pf.CarrierT.carrier_input_exists_repaired
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:52.398809+00:00
-- url     : https://prove2.me/theorems/9bf72d3b-c670-55fb-afcd-c5b79eba1af1
-- title:
--   Carrier T: carrier input exists repaired
-- statement:
--   The Carrier T construction uses the carrier input exists repaired property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierInputExistsRepaired.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierInputExistsRepaired.lean#L17-L43

import Mathlib
import Definitions.hex_b1.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsBuilt
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_d0.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopPSD
import Definitions.hex_14.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsRepaired
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCMT2

theorem Formalism.L2.SG.Pf.CarrierT.carrier_input_exists_repaired (hPA : Formalism.FourierDecayAlt.P5.ThmPActual)
    (hLEM : Formalism.FourierDecayAlt.MA.LemmaEModel) (hMP : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2)
    (hBB : Formalism.FourierDecayAlt.KB.BuiltBounds2) (Cb : ℝ) :
    ∃ C₆ Cc C₄ : ℝ, 0 < C₆ ∧ 1 ≤ C₄ ∧ ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ)
      (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (FdN FdN' : Set X.B.I.Ginf)
      (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
      (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (jn CA : ℝ)
      (G0 : Formalism.FourierDecayAlt.Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ),
      CarrierDataBound X u u' sc i0 i0' FdN FdN' νq jn CA G0 de de' l C₆ Cc Cb →
      CarrierInput X u u' sc i0 i0' FdN FdN' νq δ M C₄ jn CA G0 de de' l := by sorry
