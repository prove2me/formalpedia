-- Prove2me | Theorems.hex_74.hex_c6.Thm_GlobalTheory_WeakClosed_TiltUnif_eq_zero_of_forall_dvd
-- name    : GlobalTheory.WeakClosed.TiltUnif.eq_zero_of_forall_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:38.872925+00:00
-- url     : https://prove2.me/theorems/74c6eb22-ce4f-508e-8bd2-fe940854c733
-- title:
--   Tilt Unif: eq zero of forall dvd
-- statement:
--   The Tilt Unif construction uses the eq zero of forall dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L31-L38

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_bf.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonRootSubOneIsPseudoUniformizerTilt
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd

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
open GlobalTheory GlobalTheory.WeakClosed GlobalTheory.WeakClosed.TiltUnif

theorem GlobalTheory.WeakClosed.TiltUnif.eq_zero_of_forall_dvd {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ)
    (b : OCb l) (hb : ∀ m : ℕ, (AI.εroot s - 1) ^ m ∣ b) : b = 0 := by sorry
