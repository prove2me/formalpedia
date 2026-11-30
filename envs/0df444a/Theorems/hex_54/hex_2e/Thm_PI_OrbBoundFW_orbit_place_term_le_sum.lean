-- Prove2me | Theorems.hex_54.hex_2e.Thm_PI_OrbBoundFW_orbit_place_term_le_sum
-- name    : PI.OrbBoundFW.orbit_place_term_le_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:46:57.453551+00:00
-- url     : https://prove2.me/theorems/542e55af-cb3b-574a-a757-c7faf81419ef
-- title:
--   Orb Bound FW: orbit place term le sum
-- statement:
--   The Orb Bound FW construction uses the orbit place term le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L136-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L136-L218

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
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

theorem PI.OrbBoundFW.orbit_place_term_le_sum {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (K : Consts) (hK1 : 0 ≤ K.dl1)
    (hK2 : 0 ≤ K.dl2) {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) {i : ℕ} (hi : i < D.R.m)
    {r : Pl D} (hr : r ∈ repsPl X p) (hk : r ∈ kindBC D p)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) :
    g0Pl X K p (i + 1) r ≤ ∑ s ∈ (orbLoc E p h u i r Th).TT, (orbLoc E p h u i r Th).baseTerm s := by sorry
