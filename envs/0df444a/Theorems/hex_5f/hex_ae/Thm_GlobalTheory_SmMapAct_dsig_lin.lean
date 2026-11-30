-- Prove2me | Theorems.hex_5f.hex_ae.Thm_GlobalTheory_SmMapAct_dsig_lin
-- name    : GlobalTheory.SmMapAct.dsig_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:27.999611+00:00
-- url     : https://prove2.me/theorems/5fae57b5-c945-5a08-a9aa-7125835556c3
-- title:
--   Sm Map Act: dsig lin
-- statement:
--   The Sm Map Act construction uses the dsig lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L98-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothMapsClosure.lean#L98-L107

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
variable {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {R : Rep k r}

theorem GlobalTheory.SmMapAct.dsig_lin (hK : PI.KFinSmooth) (hR : R.IsDS ε mu) {X : Mx k r} (hX : InLieHpk k r X) (a : ℂ)
    {v w : R.H} (hv : v ∈ R.sm) (hw : w ∈ R.sm) :
    dsig (k := k) (r := r) R.σ X (a • v + w) =
      a • dsig (k := k) (r := r) R.σ X v + dsig (k := k) (r := r) R.σ X w := by sorry
