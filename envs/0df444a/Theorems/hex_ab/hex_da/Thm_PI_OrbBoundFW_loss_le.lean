-- Prove2me | Theorems.hex_ab.hex_da.Thm_PI_OrbBoundFW_loss_le
-- name    : PI.OrbBoundFW.loss_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:45.06015+00:00
-- url     : https://prove2.me/theorems/abda3d4e-b63f-4815-8e8f-1c26863159f5
-- title:
--   Orb Bound FW: loss le
-- statement:
--   The Orb Bound FW construction uses the loss le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/LossLe.lean#L13-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/LossLe.lean#L13-L81

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_7d.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.loss_le {X : Inst D L} {E : Ent D} (hS : Shape D L X E) {C6 C : ℝ} {K : Consts} {ce : ErrC}
    (hC : CLarge C6 C K ce) {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (hp : (p : ℝ) ≤ L.sc.X'' D.R.n) {i : ℕ}
    (hi : i < D.R.m) (r : Pl D) :
    C * ((nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * (Real.logb p (L.sc.a ^ 2) + 1)) ≤
      (nP D p : ℝ) * (D.R.N (i + 1 - 1) : ℝ) * (D.R.N (i + 1) : ℝ) *
          (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) +
        (K.dl1 * (nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) +
          K.dl2 * (topsOrb D p r : ℝ) * Real.logb p (2 * L.sc.a) ^ 2) := by sorry
