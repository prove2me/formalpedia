-- Prove2me | Theorems.hex_60.hex_55.Thm_P2M_GlobalTheory_T_compactSpace_aTop__e407b6c2e70b
-- name    : P2M_GlobalTheory_T_compactSpace_aTop__e407b6c2e70b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:02:30.833028+00:00
-- url     : https://prove2.me/theorems/60552637-919f-5245-b8fc-c84262739830
-- title:
--   P2 M Global Theory T compact Space a Top  e407b6c2e70b: P2 M Global Theory T compact Space a Top  e407b6c2e70b
-- statement:
--   The P2 M Global Theory T compact Space a Top  e407b6c2e70b construction uses the P2 M Global Theory T compact Space a Top  e407b6c2e70b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactSpaceATopStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactSpaceATopStatement.lean#L13-L14

import Mathlib
import Definitions.hex_e4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactSpaceATop
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_27.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactSpaceATopStatement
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

theorem P2M_GlobalTheory_T_compactSpace_aTop__e407b6c2e70b : ∀ {l : ℕ} [Fact l.Prime] {K LL : FinExt l} {e : ℕ} (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)), letI := aTop (K := K) bO; CompactSpace (AA K LL) := by sorry

alias «GlobalTheory».«T».«compactSpace_aTop'» := P2M_GlobalTheory_T_compactSpace_aTop__e407b6c2e70b
