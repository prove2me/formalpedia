-- Prove2me | Theorems.hex_6d.hex_cd.Thm_GlobalTheory_GenUnr_finite_classes_mod_pow
-- name    : GlobalTheory.GenUnr.finite_classes_mod_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:37.467961+00:00
-- url     : https://prove2.me/theorems/6dcd1719-9506-54cf-a9c1-c2c1e2f38e92
-- title:
--   Gen Unr: finite classes mod pow
-- statement:
--   The Gen Unr construction uses the finite classes mod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesModUniformizerPowMatrices.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesModUniformizerPowMatrices.lean#L7-L41

import Mathlib
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesModUniformizerPowMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.GenUnr

theorem GlobalTheory.GenUnr.finite_classes_mod_pow (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]
    (r t : ℕ) (ϖ : O) (hϖ : Irreducible ϖ) (N : ℕ) :
    ∃ T : Finset (Matrix (Fin r ⊕ Fin t) (Fin r) K),
      ∀ (x : Matrix (Fin r ⊕ Fin t) (Fin r) K) (z : Matrix (Fin r ⊕ Fin t) (Fin r) O),
        algebraMap O K (ϖ ^ N) • x = z.map (algebraMap O K) →
        ∃ y ∈ T, ∃ z' : Matrix (Fin r ⊕ Fin t) (Fin r) O,
          x = y + (ϖ ^ N • z').map (algebraMap O K) := by sorry
