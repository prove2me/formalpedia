-- Prove2me | Theorems.hex_6c.hex_47.Thm_GlobalTheory_LCrConj_main
-- name    : GlobalTheory.LCrConj.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:26.515292+00:00
-- url     : https://prove2.me/theorems/6c476a6e-83de-537f-bea1-6703f6c6dc33
-- title:
--   LCr Conj: main
-- statement:
--   The LCr Conj construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/IsLCrystallineConjByInvariant.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/IsLCrystallineConjByInvariant.lean#L55-L69

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_fa.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_IsLCrystallineConjByInvariant
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory.LCrConj

theorem GlobalTheory.LCrConj.main : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] (r : GQ l →* GG 3 B) (h : GL (Fin 3) B), HasMult D.η r → (∀ a b, QCont l fun g => (r g).mat a b) → D.IsLCr (conjBy h r) → D.IsLCr r := by sorry
