-- Prove2me | Theorems.hex_d1.hex_ab.Thm_P2M_GlobalTheory_T_exists_prime_natCast_mem_pow_of_ringHom__31d835ed737a
-- name    : P2M_GlobalTheory_T_exists_prime_natCast_mem_pow_of_ringHom__31d835ed737a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:23.189336+00:00
-- url     : https://prove2.me/theorems/d1abea1d-13d4-517a-8964-1f34de7792fd
-- title:
--   P2 M Global Theory T exists prime nat Cast mem pow of ring Hom  31d835ed737a: P2 M Global Theory T exists prime nat Cast mem pow of ring Hom  31d835ed737a
-- statement:
--   The P2 M Global Theory T exists prime nat Cast mem pow of ring Hom  31d835ed737a construction uses the P2 M Global Theory T exists prime nat Cast mem pow of ring Hom  31d835ed737a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNatCastMemPowOfRingHomStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNatCastMemPowOfRingHomStatement.lean#L10-L11

import Mathlib
import Definitions.hex_74.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNatCastMemPowOfRingHom
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNatCastMemPowOfRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_prime_natCast_mem_pow_of_ringHom__31d835ed737a : ∀ (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] (f : F →+* H) (w : HeightOneSpectrum (𝓞 F)) (p n : ℕ), (p : 𝓞 F) ∈ w.asIdeal ^ n → ∃ P : Ideal (𝓞 H), P.IsPrime ∧ P ≠ ⊥ ∧ (p : 𝓞 H) ∈ P ^ n := by sorry

alias «GlobalTheory».«T».«exists_prime_natCast_mem_pow_of_ringHom'» := P2M_GlobalTheory_T_exists_prime_natCast_mem_pow_of_ringHom__31d835ed737a
