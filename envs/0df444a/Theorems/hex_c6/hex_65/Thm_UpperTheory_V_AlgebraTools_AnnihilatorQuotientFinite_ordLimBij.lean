-- Prove2me | Theorems.hex_c6.hex_65.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordLimBij
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimBij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:26:20.793019+00:00
-- url     : https://prove2.me/theorems/c665599c-23d9-4437-8697-4858a948cf9e
-- title:
--   Annihilator Quotient Finite: ord Lim Bij
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Lim Bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L195-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L195-L231

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimBij :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} [IsAdicComplete I M] (U e : Module.End R M), (∀ k : ℕ, ∃ (Uk ek : Module.End R (M ⧸ (I ^ k • ⊤ : Submodule R M))) (n : ℕ), (∀ x, Uk (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U x)) ∧ IsOrdProj ⊥ Uk ek ∧ (∀ y, (Uk ^ n) (y - ek y) = 0) ∧ ∀ x, ek (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x)) → IsOrdProj I U e := by sorry
