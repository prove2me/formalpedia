-- Prove2me | Theorems.hex_d1.hex_c5.Thm_PI_OrbJet_restricted_single_jet_equation
-- name    : PI.OrbJet.restricted_single_jet_equation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:26.127936+00:00
-- url     : https://prove2.me/theorems/d1c5b9a1-7344-5cb4-9945-00a8269490ab
-- title:
--   Orb Jet: restricted single jet equation
-- statement:
--   The Orb Jet construction uses the restricted single jet equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/RestrictedSingleJetEquation.lean#L15-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/RestrictedSingleJetEquation.lean#L15-L116

import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
import Definitions.hex_5a.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_RestrictedSingleJetEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}

theorem PI.OrbJet.restricted_single_jet_equation (p : ℕ) [Fact p.Prime] (hn : nP D p = 1) {N0 N1 : ℕ} (z : Pl D)
    (Th U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) (ep0 : ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod 2) ℂ_[p]) (hbe : ∀ z, constantCoeff (be z) = 0)
    (ep sg : Pl D → ℂ_[p])
    (hEq : subst (fun v : Pl D × Fin N0 × Fin N1 => C ep0 * logPl D p v) Th =
        U * subst (logPl D p (β := Fin N0 × Fin N1))
          (OJ.expS ℂ_[p] (∑ z : Pl D, (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
            subst (fun s : ZMod 2 => if s = 0 then
                (X (z, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
              else C (ep z) * X (z, a, b)) (be z)))) :
    subst (fun v : ZMod 1 × Fin N0 × Fin N1 => C ep0 * jetLogG p 1 v) (restr1 D p z Th) =
      killCompl (embOne z N0 N1) U * subst (jetLogG p 1 (β := Fin N0 × Fin N1))
        (OJ.expS ℂ_[p] ((sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
          subst (fun s : ZMod 2 => if s = 0 then
              (X ((0 : ZMod 1), a, b) : MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p])
            else C (ep z) * X ((0 : ZMod 1), a, b)) (be z))) := by sorry
