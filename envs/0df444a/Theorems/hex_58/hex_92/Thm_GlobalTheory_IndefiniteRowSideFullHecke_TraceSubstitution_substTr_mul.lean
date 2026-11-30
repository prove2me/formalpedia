-- Prove2me | Theorems.hex_58.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceSubstitution_substTr_mul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.substTr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:42.886152+00:00
-- url     : https://prove2.me/theorems/58928e7c-c65a-5971-abaf-f9b1f3282633
-- title:
--   Trace Substitution: subst Tr mul
-- statement:
--   The Trace Substitution construction uses the subst Tr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L64-L72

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.substTr_mul {r r' r'' n : ℕ} (x' : Matrix (Fin r'') (Fin r') ℂ) (x : Matrix (Fin r') (Fin r) ℂ) :
    substTr n (x' * x) = (substTr n x').comp (substTr n x) := by sorry
