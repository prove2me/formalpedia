-- Prove2me | Theorems.hex_78.hex_46.Thm_GlobalTheory_PrincipalPolPairing_inverse_bc
-- name    : GlobalTheory.PrincipalPolPairing.inverse_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:52:35.083311+00:00
-- url     : https://prove2.me/theorems/7846d5f1-e3f6-5b60-bcbc-0f6d7edb43f9
-- title:
--   Principal Pol Pairing: inverse bc
-- statement:
--   The Principal Pol Pairing construction uses the inverse bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L153-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L153-L165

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.PrincipalPolPairing.inverse_bc [Module.Finite R M] [Module.Projective R M] (hf : Function.Bijective (liftSemi f))
    {φ : Dual R M →ₗ[R] Dual R M →ₗ[R] R} {φ' : Dual R' M' →ₗ[R'] Dual R' M' →ₗ[R'] R'}
    (hφ' : φ'.IsPerfPair)
    (k : ∀ (x : Dual R M) (x' : Dual R' M') (y : Dual R M) (y' : Dual R' M'),
      (∀ c, x' (f c) = algebraMap R R' (x c)) → (∀ c, y' (f c) = algebraMap R R' (y c)) →
        φ' x' y' = algebraMap R R' (φ x y))
    {b : M →ₗ[R] M →ₗ[R] R} {b' : M' →ₗ[R'] M' →ₗ[R'] R'} (hb : ∀ s y, φ (b s) y = y s)
    (hb' : ∀ s y, φ' (b' s) y = y s) (s t : M) : b' (f s) (f t) = algebraMap R R' (b s t) := by sorry
