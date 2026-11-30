-- Prove2me | Theorems.hex_95.hex_3d.Thm_Formalism_L2_SG_Pf_SRL_srLift_field
-- name    : Formalism.L2.SG.Pf.SRL.srLift_field
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:45:13.152241+00:00
-- url     : https://prove2.me/theorems/953d6d55-3116-40e6-988c-2eb3680e421d
-- title:
--   SRL: sr Lift field
-- statement:
--   The SRL construction uses the sr Lift field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L39-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L39-L112

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {k : Type*} [Field k] {n : ℕ}

theorem Formalism.L2.SG.Pf.SRL.srLift_field (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (K : Submodule k (Fin (n + 1) → k))
    (hA : ∀ i, A i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hK : ∀ v, ∃ x, v - A *ᵥ x ∈ K) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) k, (∀ j, (fun i => H i j) ∈ K) ∧ (∀ i, H i (Fin.last n) = 0) ∧
      (A + H).det ≠ 0 := by sorry
