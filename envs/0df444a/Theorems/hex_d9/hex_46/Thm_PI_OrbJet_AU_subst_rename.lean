-- Prove2me | Theorems.hex_d9.hex_46.Thm_PI_OrbJet_AU_subst_rename
-- name    : PI.OrbJet.AU.subst_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:28.733729+00:00
-- url     : https://prove2.me/theorems/d9460cec-3f5d-5bce-8c61-9f38e9e5d0fa
-- title:
--   AU: subst rename
-- statement:
--   The AU construction uses the subst rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L13-L43

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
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
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.subst_rename {β : Type} [Finite β] (ep : ℂ_[p]) (r : Pl D) (F : MvPowerSeries (ZMod (nP D p) × β) ℂ_[p]) :
    subst (fun v : Pl D × β => C ep * logPl D p v) (rename (pE D p r β) F) =
      rename (pE D p r β) (subst (fun w : ZMod (nP D p) × β => C ep * jetLogG p (nP D p) w) F) := by sorry
