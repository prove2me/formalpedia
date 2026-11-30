-- Prove2me | Theorems.hex_49.hex_06.Thm_Formalism_L2_SG_Pf_SRL_srLift_of_finite
-- name    : Formalism.L2.SG.Pf.SRL.srLift_of_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:46.362135+00:00
-- url     : https://prove2.me/theorems/49065e01-26dc-4fd1-98b0-2269bf4be644
-- title:
--   SRL: sr Lift of finite
-- statement:
--   The SRL construction uses the sr Lift of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L210-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L210-L253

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
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.SRL.srLift_of_finite (hfin : {m : Ideal R | m.IsMaximal}.Finite) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (K : Submodule R (Fin (n + 1) → R)) (hA : ∀ i, A i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hK : ∀ v, ∃ x, v - A *ᵥ x ∈ K) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) R, (∀ j, (fun i => H i j) ∈ K) ∧ (∀ i, H i (Fin.last n) = 0) ∧
      IsUnit (A + H).det := by sorry
