-- Prove2me | Theorems.hex_6c.hex_93.Thm_GlobalTheory_KapLat_exists_orthonormal_of_selfDual
-- name    : GlobalTheory.KapLat.exists_orthonormal_of_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:41:33.137312+00:00
-- url     : https://prove2.me/theorems/6c93c07f-6618-593d-9953-857d42a55a08
-- title:
--   Kap Lat: exists orthonormal of self Dual
-- statement:
--   The Kap Lat construction uses the exists orthonormal of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModelOfSelfDualLatticeCountNeZero.lean#L15-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModelOfSelfDualLatticeCountNeZero.lean#L15-L86

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedIntegralUnitEqNormUnramifiedStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOrthogonalUnitNormExtensionStatement
import Definitions.hex_34.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasisStatement
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat

theorem GlobalTheory.KapLat.exists_orthonormal_of_selfDual (K : GlobalTheory.UnitLemma.UQ) (V : Type) [AddCommGroup V] [Module K.E V]
    [Module K.O V] [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (h : V → V → K.E)
    (hadd : ∀ y y' z, h (y + y') z = h y z + h y' z) (hsmul : ∀ (a : K.E) y z, h (a • y) z = a * h y z)
    (hsym : ∀ y z, h z y = K.c (h y z)) (L : Submodule K.O V) (hfg : L.FG)
    (hsp : Submodule.span K.E (L : Set V) = ⊤) (hsd : ∀ y, y ∈ L ↔ ∀ z ∈ L, h y z ∈ (algebraMap K.O K.E).range) :
    ∃ b : Module.Basis (Fin (Module.finrank K.E V)) K.E V, ∀ i j, h (b i) (b j) = if i = j then 1 else 0 := by sorry
