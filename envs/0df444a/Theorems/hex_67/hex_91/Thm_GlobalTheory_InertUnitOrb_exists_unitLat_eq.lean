-- Prove2me | Theorems.hex_67.hex_91.Thm_GlobalTheory_InertUnitOrb_exists_unitLat_eq
-- name    : GlobalTheory.InertUnitOrb.exists_unitLat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:46:25.009834+00:00
-- url     : https://prove2.me/theorems/6791f2e3-5b57-5a43-a71f-cad22fdc8ff9
-- title:
--   Inert Unit Orb: exists unit Lat eq
-- statement:
--   The Inert Unit Orb construction uses the exists unit Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertOrbitalIntegralUnitEqLatticeCount.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertOrbitalIntegralUnitEqLatticeCount.lean#L24-L24

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeIsLatticeSelfDualHermitianModelStatement
import Definitions.hex_27.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLatticeStableIffConjIntegralStatement
import Definitions.hex_2c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeEqIffInvMulIntegralStatement
import Definitions.hex_6d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeStandardHermitianStatement
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryCentralizerEquivNormOneTorusStatement
import Definitions.hex_7c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerIffIntegralUnitsOfModelStatement
import Definitions.hex_3a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralIndicatorEqFinsumRelIndexStatement
import Definitions.hex_85.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexEqOfMulEquivSubgroupStatement
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertOrbitalIntegralUnitEqLatticeCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_67.Thm_GlobalTheory_InertUnitOrb_LatOnto_exists_unitLat_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
open GlobalTheory GlobalTheory.InertUnitOrb
open GlobalTheory.UnitLemma

theorem GlobalTheory.InertUnitOrb.exists_unitLat_eq : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (K : UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → ∀ (n : ℕ) (B : InvAlg K) (ψ : B.A ≃ₗ[K.E] (Fin n → K.E)), ∀ (x : B.Aˣ), B.σ (x : B.A) = x → (∀ y z, stdH K n (ψ y) (ψ z) = B.herm x y z) → ∀ L : Submodule K.O B.A, IsLat K.O K.E L → (∀ y, y ∈ L ↔ ∀ z ∈ L, B.herm x y z ∈ (algebraMap K.O K.E).range) → ∃ q : UL n w, unitLat e B ψ q = L := by sorry
