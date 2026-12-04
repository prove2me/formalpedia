-- Prove2me | Theorems.hex_a0.hex_fc.Thm_Formalism_IndefR_Eqv_md_fun_succ
-- name    : Formalism.IndefR.Eqv.md_fun_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:02:13.507266+00:00
-- url     : https://prove2.me/theorems/a0fc5ee3-342c-56e7-9c3b-afda2f94a9c5
-- title:
--   Eqv: md fun succ
-- statement:
--   The Eqv construction uses the md fun succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MdTendstoSeq.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MdTendstoSeq.lean#L16-L21

import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.md_fun_succ (φ : WO S T → (Fin k → ℝ) → ℂ) (n : ℕ) (v : Fin (n + 1) → (Fin k → ℝ)) (h : ℝ) (a : Fin k → ℝ) :
    (fun y => md (φ y) (n + 1) v h a) = ((h : ℂ)⁻¹) • ((fun y => md (φ y) n (Fin.tail v) h (a + h • v 0)) +
      (-1 : ℂ) • (fun y => md (φ y) n (Fin.tail v) h a)) := by sorry
