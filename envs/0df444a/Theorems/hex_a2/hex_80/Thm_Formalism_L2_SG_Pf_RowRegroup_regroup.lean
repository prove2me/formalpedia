-- Prove2me | Theorems.hex_a2.hex_80.Thm_Formalism_L2_SG_Pf_RowRegroup_regroup
-- name    : Formalism.L2.SG.Pf.RowRegroup.regroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:41.088487+00:00
-- url     : https://prove2.me/theorems/a28063d1-0b52-511b-bd16-edc3b69efab5
-- title:
--   Row Regroup: regroup
-- statement:
--   The Row Regroup construction uses the regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L38-L71

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_0d.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Regroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowRegroup
variable {ι α Q E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Formalism.L2.SG.Pf.RowRegroup.regroup (vec : ι → E) (hv : Summable fun t => ‖vec t‖) (P : ι → Prop) (q : ι → Q)
    (A : Q → Set ι) (hA : ∀ c s, s ∈ A c ↔ P s ∧ q s = c) :
    (∀ c, Summable fun s : A c => ‖vec s‖) ∧
      Summable (fun c => ‖∑' s : A c, vec s‖ ^ 2) ∧
      ∑' p : ι × ι, {p : ι × ι | P p.1 ∧ P p.2 ∧ q p.1 = q p.2}.indicator
          (fun p => (inner ℂ (vec p.1) (vec p.2)).re) p =
        ∑' c, ‖∑' s : A c, vec s‖ ^ 2 := by sorry
