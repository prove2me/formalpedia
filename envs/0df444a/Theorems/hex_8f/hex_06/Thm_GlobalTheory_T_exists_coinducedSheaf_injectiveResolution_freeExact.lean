-- Prove2me | Theorems.hex_8f.hex_06.Thm_GlobalTheory_T_exists_coinducedSheaf_injectiveResolution_freeExact
-- name    : GlobalTheory.T.exists_coinducedSheaf_injectiveResolution_freeExact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:01:32.970973+00:00
-- url     : https://prove2.me/theorems/8f062796-b2cf-5650-8332-e1aaf6b9db9b
-- title:
--   T: exists coinduced Sheaf injective Resolution free Exact
-- statement:
--   The T construction uses the exists coinduced Sheaf injective Resolution free Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoinducedSheafInjectiveResolutionFreeExactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoinducedSheafInjectiveResolutionFreeExactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ab.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExact
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coinducedSheaf_injectiveResolution_freeExact : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (J : Shv R) [Injective J], (∀ P : PSh, Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J)) → ∃ (C : Cx R) (ε : sgl ((restr φ).obj ((coind φ).obj J)) ⟶ C), C.IsStrictlyGE 0 ∧ (∀ t, Injective (C.X t)) ∧ QuasiIso ε ∧ ∀ (P : PSh) (n : ℤ), 0 < n → Subsingleton (CohomologyClass (sgl ((free R).obj P)) C n) := by sorry
