-- Prove2me | Theorems.hex_5d.hex_8d.Thm_GlobalTheory_ScalRight_aeval_prod_eq_zero_of_filtration
-- name    : GlobalTheory.ScalRight.aeval_prod_eq_zero_of_filtration
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:44.853119+00:00
-- url     : https://prove2.me/theorems/5d8dad3a-284a-5fba-88d2-ac4b3127433a
-- title:
--   Scal Right: aeval prod eq zero of filtration
-- statement:
--   The Scal Right construction uses the aeval prod eq zero of filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L165-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L165-L198

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight

theorem GlobalTheory.ScalRight.aeval_prod_eq_zero_of_filtration {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (z : G) (N : ℕ) (S : Fin (N + 1) → Subrepresentation σ)
    (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (c : Fin N → ℂ)
    (hc : ∀ t : Fin N, ∀ x ∈ (S t.succ).toSubmodule, σ z x - c t • x ∈ (S t.castSucc).toSubmodule) :
    Polynomial.aeval (σ z) (∏ t, (Polynomial.X - Polynomial.C (c t))) = 0 := by sorry
