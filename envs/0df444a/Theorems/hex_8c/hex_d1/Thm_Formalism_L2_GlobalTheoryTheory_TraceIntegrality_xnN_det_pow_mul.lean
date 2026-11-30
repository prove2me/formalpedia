-- Prove2me | Theorems.hex_8c.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_xnN_det_pow_mul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.xnN_det_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:47.668128+00:00
-- url     : https://prove2.me/theorems/8cd1bed5-17d1-503c-bf0d-fd3d618ec625
-- title:
--   Trace Integrality: xn N det pow mul
-- statement:
--   The Trace Integrality construction uses the xn N det pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L203-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L203-L213

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.xnN_det_pow_mul {m : ℕ} (ν : Fin (m + 1) → ℕ) (hν : Antitone ν) (c : ℕ) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℂ)
    (hf : f ∈ weyl ℂ (m + 1) (m + 1) le_rfl ν) :
    Formalism.BranchingDeterminantCap.xnN (lpMinor ℂ (r := m + 1) (n := m + 1) (m + 1) le_rfl le_rfl ^ c * f) = detConst ν c * Formalism.BranchingDeterminantCap.xnN f := by sorry
