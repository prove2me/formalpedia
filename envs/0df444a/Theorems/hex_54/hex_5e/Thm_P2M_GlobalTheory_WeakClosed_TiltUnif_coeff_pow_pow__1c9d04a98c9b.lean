-- Prove2me | Theorems.hex_54.hex_5e.Thm_P2M_GlobalTheory_WeakClosed_TiltUnif_coeff_pow_pow__1c9d04a98c9b
-- name    : P2M_GlobalTheory_WeakClosed_TiltUnif_coeff_pow_pow__1c9d04a98c9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:12.363563+00:00
-- url     : https://prove2.me/theorems/545e28fa-0aaf-5037-8117-5a3d1bcbc9ee
-- title:
--   P2 M Global Theory Weak Closed Tilt Unif coeff pow pow  1c9d04a98c9b: P2 M Global Theory Weak Closed Tilt Unif coeff pow pow  1c9d04a98c9b
-- statement:
--   The P2 M Global Theory Weak Closed Tilt Unif coeff pow pow  1c9d04a98c9b construction uses the P2 M Global Theory Weak Closed Tilt Unif coeff pow pow  1c9d04a98c9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonRootSubOneIsPseudoUniformizerTilt.lean#L25-L29

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_bf.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonRootSubOneIsPseudoUniformizerTilt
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

theorem P2M_GlobalTheory_WeakClosed_TiltUnif_coeff_pow_pow__1c9d04a98c9b {l : ℕ} [Fact l.Prime] (x : OCb l) (k : ℕ) :
    PreTilt.coeff k (x ^ l ^ k) = PreTilt.coeff 0 x := by sorry

alias «GlobalTheory».«WeakClosed».«TiltUnif».«coeff_pow_pow'» := P2M_GlobalTheory_WeakClosed_TiltUnif_coeff_pow_pow__1c9d04a98c9b
