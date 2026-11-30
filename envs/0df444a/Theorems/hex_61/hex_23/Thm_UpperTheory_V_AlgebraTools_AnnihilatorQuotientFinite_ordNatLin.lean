-- Prove2me | Theorems.hex_61.hex_23.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNatLin
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:10:24.294945+00:00
-- url     : https://prove2.me/theorems/61234a57-0157-4f93-b949-ba9e1d4537cf
-- title:
--   Annihilator Quotient Finite: ord Nat Lin
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Nat Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L97-L101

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R} [IsHausdorff I N] {U e : Module.End R M} {U' e' : Module.End R N}, IsOrdProj I U e → IsOrdProj I U' e' → ∀ (f : M →ₗ[R] N), (∀ x, f (U x) = U' (f x)) → f ∘ₗ e = e' ∘ₗ f := by sorry
