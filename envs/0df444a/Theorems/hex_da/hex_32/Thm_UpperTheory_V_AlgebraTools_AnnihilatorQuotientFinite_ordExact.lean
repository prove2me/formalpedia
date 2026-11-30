-- Prove2me | Theorems.hex_da.hex_32.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExact
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:51.198598+00:00
-- url     : https://prove2.me/theorems/da32dc38-7717-537b-a18c-afe4a5267457
-- title:
--   Annihilator Quotient Finite: ord Exact
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L312-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L312-L330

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExact :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {Q : Type*} [AddCommGroup Q] [Module R Q] {I : Ideal R}, OrdAdm M I → OrdAdm N I → ∀ {U : Module.End R M} {V : Module.End R N} {W : Module.End R Q} (f : M →ₗ[R] N) (g : N →ₗ[R] Q) (hf : ∀ x, f (U x) = V (f x)) (hg : ∀ x, g (V x) = W (g x)), Function.Exact f g → Function.Exact (ordMap (A' := R) f hf) (ordMap (A' := R) g hg) := by sorry
