-- Prove2me | Theorems.hex_73.hex_7b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_vecOf_nsmul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.vecOf_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:03:02.854966+00:00
-- url     : https://prove2.me/theorems/737b8d62-a407-4e71-9552-b5c6d57f18cb
-- title:
--   Moment Comb Splitting: vec Of nsmul
-- statement:
--   The Moment Comb Splitting construction uses the vec Of nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L119-L123

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.vecOf_nsmul (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (n : ℕ)
    (A : Matrix (Fin N') (Fin N) D.host.E) : vecOf D cc δ ((n : D.host.E) • A) = n • vecOf D cc δ A := by sorry
