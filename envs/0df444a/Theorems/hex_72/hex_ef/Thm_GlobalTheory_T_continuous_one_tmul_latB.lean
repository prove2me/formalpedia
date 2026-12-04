-- Prove2me | Theorems.hex_72.hex_ef.Thm_GlobalTheory_T_continuous_one_tmul_latB
-- name    : GlobalTheory.T.continuous_one_tmul_latB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:21:52.725477+00:00
-- url     : https://prove2.me/theorems/72ef6965-3725-5101-98f4-664eaaac5b55
-- title:
--   T: continuous one tmul lat B
-- statement:
--   The T construction uses the continuous one tmul lat B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOneTmulStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOneTmulStatement.lean#L13-L14

import Mathlib
import Definitions.hex_c2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOneTmul
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOneTmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_one_tmul_latB : ∀ {l : ℕ} [Fact l.Prime] {K LL : FinExt l} (T : Lt K LL) {d : ℕ} (b : LatB T d), letI := twTop T b; Continuous fun t : ↥T.L.T => (1 : RW LL) ⊗ₜ[↥(OL LL)] t := by sorry
