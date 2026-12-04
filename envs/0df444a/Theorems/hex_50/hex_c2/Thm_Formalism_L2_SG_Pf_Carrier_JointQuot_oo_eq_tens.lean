-- Prove2me | Theorems.hex_50.hex_c2.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_oo_eq_tens
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.oo_eq_tens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:19:22.392669+00:00
-- url     : https://prove2.me/theorems/50c2994f-5514-5474-8ec2-6e7d5c7a5058
-- title:
--   Joint Quot: oo eq tens
-- statement:
--   The Joint Quot construction uses the oo eq tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuot.lean#L143-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuot.lean#L143-L232

import Mathlib
import Definitions.hex_10.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPf
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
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
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.oo_eq_tens (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (γ : X.B.I.Ginf)
    (μR νq : Measure X.B.I.Ginf) (S : Set X.B.I.Ginf) (hS0 : μR Sᶜ = 0)
    (b : X.B.I.Ginf → ℝ≥0∞) (hbm : Measurable b) (hb1 : ∀ x, ∫⁻ s, b (s * x) ∂μR = 1)
    (ν : ∀ v : InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (hσ : ∀ v, SigmaFinite (ν v))
    (hq : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR νq)
    (hp : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR (Measure.pi ν))
    (hinv : ∀ s ∈ S, ∀ x, ooF X u u' γ (s * x) = ooF X u u' γ x) (y : ∀ v, X.Vloc u' v) :
    (haveI := FiniteDimensional.complete ℂ (X.Vpi u);
      Formalism.L2.SG.TermOp.OO νq Set.univ (X.Wu u) (X.Wu u') γ) (X.tensU u' y) =
    X.tensU u (fun v => (haveI := FiniteDimensional.complete ℂ (X.Vloc u v);
      Jv (ν v) (X.Wloc u v) (X.Wloc u' v) (γ v)) (y v)) := by sorry
