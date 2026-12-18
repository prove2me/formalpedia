-- Prove2me | Theorems.hex_a1.hex_7e.Thm_GlobalTheory_QuotientCardinalityFinrank_quot_equiv_pi
-- name    : GlobalTheory.QuotientCardinalityFinrank.quot_equiv_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:33:14.576388+00:00
-- url     : https://prove2.me/theorems/a17e7995-5f81-52f3-8a70-61596ffa0d7f
-- title:
--   Quotient Cardinality Finrank: quot equiv pi
-- statement:
--   The Quotient Cardinality Finrank construction uses the quot equiv pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RemainderTermSummable.lean#L125-L137

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory GlobalTheory.QuotientCardinalityFinrank

theorem GlobalTheory.QuotientCardinalityFinrank.quot_equiv_pi (K : Type) [Field K] [NumberField K] (L : Type) [AddCommGroup L]
    [Module (𝓞 K) L] [Module.Free ℤ L] [Module.Finite ℤ L] [Module.IsTorsionFree (𝓞 K) L] (r : ℕ)
    (hr : Module.finrank ℤ L = r * Module.finrank ℚ K) (ℓ : ℕ) (hℓ : ℓ.Prime) (j : ℕ) :
    Nonempty ((Fin r → 𝓞 K ⧸ Ideal.span {((ℓ ^ j : ℕ) : 𝓞 K)}) ≃ₗ[𝓞 K ⧸ Ideal.span {((ℓ ^ j : ℕ) : 𝓞 K)}]
      L ⧸ (Ideal.span {((ℓ ^ j : ℕ) : 𝓞 K)} • ⊤ : Submodule (𝓞 K) L)) := by sorry
