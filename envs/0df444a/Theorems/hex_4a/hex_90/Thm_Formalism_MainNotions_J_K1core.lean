-- Prove2me | Theorems.hex_4a.hex_90.Thm_Formalism_MainNotions_J_K1core
-- name    : Formalism.MainNotions.J.K1core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:27.958136+00:00
-- url     : https://prove2.me/theorems/4a90a888-80a4-5b0c-8ed7-4f2ac2051127
-- title:
--   J: K1core
-- statement:
--   The J construction uses the K1core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L77-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean#L77-L150

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem Formalism.MainNotions.J.K1core {ι : Type} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] (Oc : Subring Kc)
    (witt_mem_integers_Cp : ∀ x : WW p, algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) x) ∈ Oc)
    (iC : Kc →+* ℂ_[p]) (iC_int : ∀ x : Kc, x ∈ Oc ↔ ‖iC x‖ ≤ 1)
    (th : PowerSeries (WW p)) (th_zero : PowerSeries.constantCoeff th = 0) (th_unit : IsUnit (PowerSeries.coeff 1 th))
    (lgE : PowerSeries ℂ_[p])
    (th_log : PowerSeries.subst
      (PowerSeries.map (iC.comp ((algebraMap (K0 p) Kc).comp (algebraMap (WW p) (K0 p)))) th)
      (PowerSeries.map (iC.comp (algebraMap (K0 p) Kc)) (logF p)) = lgE)
    (Ph : MvPowerSeries ι (K0 p)) (hPh : constantCoeff Ph = 0) (Th : MvPowerSeries ι Kc)
    (hInt : IntegralMv (subst (diagS lgE) (map iC Th) *
      expMv (subst (diagS lgE) (map (iC.comp (algebraMap (K0 p) Kc)) Ph)))) :
    ∃ U : MvPowerSeries ι Kc, Th = map (algebraMap (K0 p) Kc) (expS p (-Ph)) * U ∧ IntR Oc (inParamK p Kc U) := by sorry
