-- Prove2me | Theorems.hex_90.hex_cb.Thm_GlobalTheory_T_bi_invariant_conjugacy_classes_finite
-- name    : GlobalTheory.T.bi_invariant_conjugacy_classes_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:31:24.834431+00:00
-- url     : https://prove2.me/theorems/90cbe58d-e20e-5699-a336-5b9ca3e724b2
-- title:
--   T: bi invariant conjugacy classes finite
-- statement:
--   The T construction uses the bi invariant conjugacy classes finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BiInvariantConjugacyClassesFinite.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BiInvariantConjugacyClassesFinite.lean#L7-L13

import Mathlib
import Definitions.hex_09.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarConjugateSubgroupIndexRatio
import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiInvariantConjugacyClassesFinite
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

theorem GlobalTheory.T.bi_invariant_conjugacy_classes_finite : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 →
    ∀ (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f →
      (∀ k ∈ L.K.toSubgroup, ∀ k' ∈ L.K.toSubgroup, ∀ g, f (k * g * k') = f g) →
    ∀ (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' →
      (∀ k ∈ K', ∀ k' ∈ K', ∀ g, f' (k * g * k') = f' g) →
      {q : GlobalTheory.LKDef.DCls G | Irreducible (Quot.out q).pol ∧ (Quot.out q).term L.K.toSubgroup f 1 K' f' ≠ 0}.Finite := by sorry
