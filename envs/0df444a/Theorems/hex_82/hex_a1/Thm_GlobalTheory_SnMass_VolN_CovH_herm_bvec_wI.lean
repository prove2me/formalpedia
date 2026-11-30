-- Prove2me | Theorems.hex_82.hex_a1.Thm_GlobalTheory_SnMass_VolN_CovH_herm_bvec_wI
-- name    : GlobalTheory.SnMass.VolN.CovH.herm_bvec_wI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:05:02.980917+00:00
-- url     : https://prove2.me/theorems/82a12e18-62f7-5d8a-9498-9787a641dd16
-- title:
--   Cov H: herm bvec w I
-- statement:
--   The Cov H construction uses the herm bvec w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L266-L268

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase

theorem GlobalTheory.SnMass.VolN.CovH.herm_bvec_wI (k r : ℕ) (l : Fin (k + 1)) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (bvec (wI k r l)) v = star (v (wI k r l)) * eps k l := by sorry
