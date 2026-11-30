-- Prove2me | Theorems.hex_ba.hex_bc.Thm_PI_OrbJet_OrbW_restricted_jet_equation
-- name    : PI.OrbJet.OrbW.restricted_jet_equation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:48:00.151185+00:00
-- url     : https://prove2.me/theorems/babc6b21-0927-5514-bea3-ee1c2fb38064
-- title:
--   Orb W: restricted jet equation
-- statement:
--   The Orb W construction uses the restricted jet equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L23-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L23-L71

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared

theorem PI.OrbJet.OrbW.restricted_jet_equation (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (R : Finset (Pl D)) (hR : IsReps D p R)
    (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p])
    (hcc : ∀ r ∈ R, constantCoeff (be r) = 0)
    (Th U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
    (hEq : subst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) Th =
      U * subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)))
    {r : Pl D} (hr : r ∈ R) :
    subst (fun v : ZMod (nP D p) × Fin N0 × Fin N1 => C ep * jetLogG p (nP D p) v) (restr D p r Th) =
      killCompl (orbEmb D p r (Fin N0 × Fin N1)) U *
        subst (jetLogG p (nP D p) (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (sg r • ∑ a : Fin N0, ∑ b : Fin N1,
          subst (fun s : ZMod (nP D p) =>
            (X (s, a, b) : MvPowerSeries (ZMod (nP D p) × Fin N0 × Fin N1) ℂ_[p])) (be r))) := by sorry
