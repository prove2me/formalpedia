-- Prove2me | Theorems.hex_55.hex_03.Thm_PI_OrbJet_AO_admissible_jet_term
-- name    : PI.OrbJet.AO.admissible_jet_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:47:56.378298+00:00
-- url     : https://prove2.me/theorems/5503c4b6-a483-5ae3-898b-4fac40386b3a
-- title:
--   AO: admissible jet term
-- statement:
--   The AO construction uses the admissible jet term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdRenameExpJetSeries.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdRenameExpJetSeries.lean#L19-L28

import Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
import Definitions.hex_2c.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdRenameExpJetSeries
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
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]

theorem PI.OrbJet.AO.admissible_jet_term {D : D7} (E : Ent D) (h5 : 5 ≤ p) (u : D.what₂.Word) (i : ℕ) (z : Pl D) (c : ℂ_[p])
    (hc : ‖c‖ = 1) (ep sg : ℂ_[p]) (hep : ‖ep‖ = 1) (hsg : sg = 1 ∨ sg = -1) (be : MvPowerSeries (ZMod 2) ℂ_[p])
    (hbe : OJ.B1 p 2 be ∧ OJ.B2 p 2 be ∧ OJ.B3 p 2 be ∧ OJ.B4 p 2 be)
    (j : ZMod 1 × Fin (D.R.N i) × Fin (D.R.N (i + 1)) →₀ ℕ) :
    (oneLoc E p h5 u i z (T1 (D.R.N i) (D.R.N (i + 1)) c ep sg be j)).AdmB := by sorry
