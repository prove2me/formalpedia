-- Prove2me | Theorems.hex_ae.hex_db.Thm_Gp91_GlobalTheory_CWDeriv_cw_tendsto
-- name    : Gp91.GlobalTheory.CWDeriv.cw_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:46:57.56728+00:00
-- url     : https://prove2.me/theorems/aedbc1e7-c62a-5560-b486-d1032a2ae1eb
-- title:
--   CWDeriv: cw tendsto
-- statement:
--   The CWDeriv construction uses the cw tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L205-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L205-L219

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_97.hex_f5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.CWDeriv
open Filter Topology PI.UpqRep
open scoped ContDiff
variable {k r : ℕ}

theorem Gp91.GlobalTheory.CWDeriv.cw_tendsto {R : Rep k r} {V : Type} [NormedAddCommGroup V] {Bm : R.H → V}
    (hB : PI.BesselMapUniq.IsCWCont (k := k) (r := r) R.σ Bm) {α : Type} {l : Filter α} {u : α → R.H}
    (hu : ∀ᶠ a in l, u a ∈ R.sm)
    (h : ∀ W : List (Mx k r), (∀ X ∈ W, InLieHpk k r X) →
      Tendsto (fun a => dsigW (k := k) (r := r) R.σ W (u a)) l (𝓝 0)) :
    Tendsto (fun a => Bm (u a)) l (𝓝 0) := by sorry
