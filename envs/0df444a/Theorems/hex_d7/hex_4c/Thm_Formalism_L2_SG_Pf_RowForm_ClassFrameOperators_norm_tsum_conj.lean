-- Prove2me | Theorems.hex_d7.hex_4c.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOperators_norm_tsum_conj
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOperators.norm_tsum_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:05:17.116953+00:00
-- url     : https://prove2.me/theorems/d74c14fc-9f1c-5b9e-a606-7256d6521507
-- title:
--   Class Frame Operators: norm tsum conj
-- statement:
--   The Class Frame Operators construction uses the norm tsum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrame.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrame.lean#L103-L111

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_d4.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrame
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOperators
open Formalism.L2.SG.PackageTie
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOperators.norm_tsum_conj {ι : Type*} (U : Wp ≃ₗᵢ[ℂ] Wp) (U' : Wq ≃ₗᵢ[ℂ] Wq) (k : ℂ) (x : ι → HS Wq Wp) :
    ‖∑' s, k • conjL U U' (x s)‖ = ‖k‖ * ‖∑' s, x s‖ := by sorry
