-- Prove2me | Theorems.hex_a4.hex_c7.Thm_GlobalTheory_ComplexifiedAction_dC_lie
-- name    : GlobalTheory.ComplexifiedAction.dC_lie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:10.647893+00:00
-- url     : https://prove2.me/theorems/a4c72edf-5d44-5849-82c5-91c052eeb691
-- title:
--   Complexified Action: d C lie
-- statement:
--   The Complexified Action construction uses the d C lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexifiedDerivedActionLieHomGramAdjoint.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexifiedDerivedActionLieHomGramAdjoint.lean#L127-L133

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionBracket
import Definitions.hex_e7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexifiedDerivedActionLieHomGramAdjoint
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
noncomputable section
open GlobalTheory GlobalTheory.ComplexifiedAction
open PI.UpqRep GlobalTheory.DerivedAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem GlobalTheory.ComplexifiedAction.dC_lie (R : Rep k r) {X : Mx k r} (hX : InLieHpk k r X) {v : R.H} (hv : v ∈ R.sm) :
    R.dC X v = dsig (k := k) (r := r) R.σ X v := by sorry
