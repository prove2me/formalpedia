-- Prove2me | Theorems.hex_54.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceSubstitution_substTr_vec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.substTr_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:43.273699+00:00
-- url     : https://prove2.me/theorems/549f3a0d-eedc-5f92-9afd-8fbe064ea614
-- title:
--   Trace Substitution: subst Tr vec
-- statement:
--   The Trace Substitution construction uses the subst Tr vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L74-L80

import Mathlib
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_ea.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowstLemmas
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution
open Formalism.GradedWeylDivisibility Formalism.L2.DIV

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.substTr_vec {r r' n : ℕ} (x : Matrix (Fin r') (Fin r) ℂ) (v : Fin r → ℂ) (s : Fin n) :
    substTr n x (∑ a, C (v a) * X (a, s)) = ∑ b, C ((x *ᵥ v) b) * X (b, s) := by sorry
