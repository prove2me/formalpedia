-- Prove2me | Theorems.hex_d6.hex_bf.Thm_GlobalTheory_LKDef_FinPairs_finite_classes_irr_term_ne_zero
-- name    : GlobalTheory.LKDef.FinPairs.finite_classes_irr_term_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:29:28.054155+00:00
-- url     : https://prove2.me/theorems/d6bfed79-ca5e-57d1-a4a7-facee57104ee
-- title:
--   Fin Pairs: finite classes irr term ne zero
-- statement:
--   The Fin Pairs construction uses the finite classes irr term ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarConjugateSubgroupIndexRatio.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarConjugateSubgroupIndexRatio.lean#L10-L20

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinpolyDefinitePairsTermNeZeroStatement
import Definitions.hex_90.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefinitePairClassesFixedMinpolyDegreeOneStatement
import Definitions.hex_09.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarConjugateSubgroupIndexRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.FinPairs

theorem GlobalTheory.LKDef.FinPairs.finite_classes_irr_term_ne_zero : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 →
    ∀ (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f →
      (∀ k ∈ L.K.toSubgroup, ∀ k' ∈ L.K.toSubgroup, ∀ g, f (k * g * k') = f g) →
    ∀ (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' →
      (∀ k ∈ K', ∀ k' ∈ K', ∀ g, f' (k * g * k') = f' g) →
      {q : GlobalTheory.LKDef.DCls G | Irreducible (Quot.out q).pol ∧ (Quot.out q).term L.K.toSubgroup f 1 K' f' ≠ 0}.Finite := by sorry
