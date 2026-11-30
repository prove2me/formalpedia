-- Prove2me | Theorems.hex_86.hex_3f.Thm_GlobalTheory_SmMapAct_cw_of_semiBd
-- name    : GlobalTheory.SmMapAct.cw_of_semiBd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:20:58.979091+00:00
-- url     : https://prove2.me/theorems/863f2d96-3084-560e-92e1-29022edf2fe1
-- title:
--   Sm Map Act: cw of semi Bd
-- statement:
--   The Sm Map Act construction uses the cw of semi Bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L31-L35

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_0a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SmMapAct
open PI.UpqRep
variable {k r : ℕ}

theorem GlobalTheory.SmMapAct.cw_of_semiBd {Wp : Type} [NormedAddCommGroup Wp] (R : Rep k r) {B : R.H → Wp} {f : R.H → ℝ}
    (h : SemiBd R f) (hle : ∀ v ∈ R.sm, ‖B v‖ ≤ f v) :
    PI.BesselMapUniq.IsCWCont (k := k) (r := r) R.σ B := by sorry
