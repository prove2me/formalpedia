-- Prove2me | Theorems.hex_ba.hex_eb.Thm_GlobalTheory_WeakClosed_continuous_inclR_io_smul
-- name    : GlobalTheory.WeakClosed.continuous_inclR_io_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:12:14.046269+00:00
-- url     : https://prove2.me/theorems/baebf084-18f1-5175-8cd9-865f3fffbfc2
-- title:
--   Weak Closed: continuous incl R io smul
-- statement:
--   The Weak Closed construction uses the continuous incl R io smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousWittCbInclusionSmulWeakTopology.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousWittCbInclusionSmulWeakTopology.lean#L81-L89

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfTailStatement
import Definitions.hex_fa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowInclRSmulMemStatement
import Definitions.hex_ff.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapPiContinuousCoordStatement
import Definitions.hex_1d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousZlSmulStatement
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopology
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
open GlobalTheory GlobalTheory.WeakClosed

theorem GlobalTheory.WeakClosed.continuous_inclR_io_smul : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l} {h : Good K s LL} {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} (E : EtSit P AI K s LL h W) (T : Lt K LL) {d e : ℕ} (b : LatB T d) (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)) (y : TW (RW LL) T), letI := twTop T b; letI := aTop (K := K) bO; Continuous fun a : AA K LL => inclR LL (E.tie.io a) • y := by sorry
