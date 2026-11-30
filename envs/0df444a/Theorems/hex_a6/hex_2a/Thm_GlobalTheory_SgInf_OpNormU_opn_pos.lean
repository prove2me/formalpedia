-- Prove2me | Theorems.hex_a6.hex_2a.Thm_GlobalTheory_SgInf_OpNormU_opn_pos
-- name    : GlobalTheory.SgInf.OpNormU.opn_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:21:18.145372+00:00
-- url     : https://prove2.me/theorems/a62a63e5-fd31-4b15-bec1-38de5dcb936a
-- title:
--   Op Norm U: opn pos
-- statement:
--   The Op Norm U construction uses the opn pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L134-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L134-L134

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OpNormU
variable {k r : ℕ}

theorem GlobalTheory.SgInf.OpNormU.opn_pos {g : Mat k r} (hg : g ∈ GG k r) : 0 < opn g := by sorry
