-- Prove2me | Theorems.hex_97.hex_3d.Thm_GlobalTheory_PDiv_ker_le_range_of_residueField
-- name    : GlobalTheory.PDiv.ker_le_range_of_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:46:58.33767+00:00
-- url     : https://prove2.me/theorems/973dd429-b249-52e6-a567-f1d8232cf20a
-- title:
--   PDiv: ker le range of residue Field
-- statement:
--   The PDiv construction uses the ker le range of residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L18-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L18-L57

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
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
open CategoryTheory TensorProduct IsLocalRing
open GlobalTheory
open GlobalTheory.PDiv

theorem GlobalTheory.PDiv.ker_le_range_of_residueField {R A B C A' B' C' : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Free R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module (ResidueField R) A'] [AddCommGroup B'] [Module (ResidueField R) B']
    [AddCommGroup C'] [Module (ResidueField R) C'] (f : A →ₗ[R] B) (g : C →ₗ[R] A)
    (f' : A' →ₗ[ResidueField R] B') (g' : C' →ₗ[ResidueField R] A')
    (a : A →ₛₗ[algebraMap R (ResidueField R)] A') (b : B →ₛₗ[algebraMap R (ResidueField R)] B')
    (c : C →ₛₗ[algebraMap R (ResidueField R)] C') (hfg : ∀ z, f (g z) = 0)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ z, a (g z) = g' (c z))
    (ha : Function.Injective (liftSemi a)) (hc : Function.Surjective (liftSemi c))
    (h : LinearMap.ker f' ≤ LinearMap.range g') : LinearMap.ker f ≤ LinearMap.range g := by sorry
