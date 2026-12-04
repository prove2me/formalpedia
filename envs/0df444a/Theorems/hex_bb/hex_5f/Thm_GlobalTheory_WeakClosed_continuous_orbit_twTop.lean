-- Prove2me | Theorems.hex_bb.hex_5f.Thm_GlobalTheory_WeakClosed_continuous_orbit_twTop
-- name    : GlobalTheory.WeakClosed.continuous_orbit_twTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:08.478373+00:00
-- url     : https://prove2.me/theorems/bb5fd157-5f37-5820-bf3e-152b14857341
-- title:
--   Weak Closed: continuous orbit tw Top
-- statement:
--   The Weak Closed construction uses the continuous orbit tw Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisOrbitWittTensorLatticeWeakTopolo.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisOrbitWittTensorLatticeWeakTopolo.lean#L17-L46

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_f3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAutCbCbTop
import Definitions.hex_62.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisOrbitWittTensorLatticeWeakTopolo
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
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.WeakClosed

theorem GlobalTheory.WeakClosed.continuous_orbit_twTop : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) {K LL : FinExt l} (T : Lt K LL) {d : ℕ} (b : LatB T d) (y : TW (RW LL) T), letI := twTop T b; Continuous fun g : ↥(GK K) => TWact (AI.gRW LL (g : GQ l)) T g y := by sorry
