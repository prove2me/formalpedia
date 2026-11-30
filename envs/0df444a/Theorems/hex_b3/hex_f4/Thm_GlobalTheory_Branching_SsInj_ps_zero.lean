-- Prove2me | Theorems.hex_b3.hex_f4.Thm_GlobalTheory_Branching_SsInj_ps_zero
-- name    : GlobalTheory.Branching.SsInj.ps_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:33:59.19289+00:00
-- url     : https://prove2.me/theorems/b3f4eb5e-b8f7-54e1-ace6-3a751c32d0f1
-- title:
--   Ss Inj: ps zero
-- statement:
--   The Ss Inj construction uses the ps zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSsIdxInjective.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSsIdxInjective.lean#L21-L21

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_58.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSsIdxInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.SsInj

theorem GlobalTheory.Branching.SsInj.ps_zero {r k : ℕ} (m : Fin r × Fin k →₀ ℕ) (t : Fin k) : ps m 0 t = 0 := by sorry
