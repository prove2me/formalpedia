-- Prove2me | Theorems.hex_71.hex_5f.Thm_GlobalTheory_ScalLeft_aeval_prod_eq_zero
-- name    : GlobalTheory.ScalLeft.aeval_prod_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:30.734331+00:00
-- url     : https://prove2.me/theorems/715f872f-1369-5356-976c-bff9065bd259
-- title:
--   Scal Left: aeval prod eq zero
-- statement:
--   The Scal Left construction uses the aeval prod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L27-L62

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft

theorem GlobalTheory.ScalLeft.aeval_prod_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) {N : ℕ}
    (S : Fin (N + 1) → Submodule ℂ V) (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤)
    (q : Fin N → Polynomial ℂ)
    (hq : ∀ (t : Fin N) (v : V), v ∈ S t.succ → Polynomial.aeval T (q t) v ∈ S t.castSucc) :
    Polynomial.aeval T (∏ t, q t) = 0 := by sorry
