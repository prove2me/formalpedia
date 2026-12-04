-- Prove2me | Theorems.hex_54.hex_c8.Thm_GlobalTheory_SplitDualLat_mem_iff
-- name    : GlobalTheory.SplitDualLat.mem_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:20:16.149483+00:00
-- url     : https://prove2.me/theorems/54c82d84-e7c3-55e5-b8bd-79d9d1e80d68
-- title:
--   Split Dual Lat: mem iff
-- statement:
--   The Split Dual Lat construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjMemCompletedLatticeIffDualSplitPlace.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjMemCompletedLatticeIffDualSplitPlace.lean#L75-L88

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDualLat
variable {D : D7}

theorem GlobalTheory.SplitDualLat.mem_iff (V : HSp D) (x : Fin V.rank → AE D) :
    (fun i => finPart D (x i)) ∈ LamHat V ↔
      ∀ z : Fin V.rank → AE D, (fun i => finPart D (z i)) ∈ LamHat V → finPart D (form V x z) ∈ intAE D := by sorry
