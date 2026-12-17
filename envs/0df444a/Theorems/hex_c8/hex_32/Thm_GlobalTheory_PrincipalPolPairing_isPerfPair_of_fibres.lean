-- Prove2me | Theorems.hex_c8.hex_32.Thm_GlobalTheory_PrincipalPolPairing_isPerfPair_of_fibres
-- name    : GlobalTheory.PrincipalPolPairing.isPerfPair_of_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:18:33.550016+00:00
-- url     : https://prove2.me/theorems/c8329382-91f2-5c1f-8bc8-629910836cc0
-- title:
--   Principal Pol Pairing: is Perf Pair of fibres
-- statement:
--   The Principal Pol Pairing construction uses the is Perf Pair of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L113-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L113-L143

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIff
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDualOfAffinePairing
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_74.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChange
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_07.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfFibres
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Module TensorProduct GlobalTheory.DeRham
open GlobalTheory GlobalTheory.PrincipalPolPairing
variable {R R' : Type} {M M' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] {f : M →ₛₗ[algebraMap R R'] M'}

theorem GlobalTheory.PrincipalPolPairing.isPerfPair_of_fibres {M : Type 1} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (φ : Dual R M →ₗ[R] Dual R M →ₗ[R] R)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω], ∃ (M' : Type 1) (_ : AddCommGroup M')
      (_ : Module Ω M') (f : M →ₛₗ[algebraMap R Ω] M') (φ' : Dual Ω M' →ₗ[Ω] Dual Ω M' →ₗ[Ω] Ω),
      Function.Bijective (liftSemi f) ∧ φ'.IsPerfPair ∧
      ∀ (x : Dual R M) (x' : Dual Ω M') (y : Dual R M) (y' : Dual Ω M'), (∀ c, x' (f c) = algebraMap R Ω (x c)) →
        (∀ c, y' (f c) = algebraMap R Ω (y c)) → φ' x' y' = algebraMap R Ω (φ x y)) :
    φ.IsPerfPair := by sorry
