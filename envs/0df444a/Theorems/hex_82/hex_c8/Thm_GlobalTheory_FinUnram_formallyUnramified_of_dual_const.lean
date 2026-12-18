-- Prove2me | Theorems.hex_82.hex_c8.Thm_GlobalTheory_FinUnram_formallyUnramified_of_dual_const
-- name    : GlobalTheory.FinUnram.formallyUnramified_of_dual_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T03:50:40.858215+00:00
-- url     : https://prove2.me/theorems/82c89054-697b-577d-895e-e9f6255a3414
-- title:
--   Fin Unram: formally Unramified of dual const
-- statement:
--   The Fin Unram construction uses the formally Unramified of dual const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDegreeOneBiholomorphism.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDegreeOneBiholomorphism.lean#L17-L22

import Mathlib
import Definitions.hex_ab.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedOfDualConstField
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionGeometricPointsEqPowTwoDim
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyAndPrimeDvdDegOfDvdNorm
import Definitions.hex_d4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDegreeOneBiholomorphism
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory.AV GlobalTheory.AV.AbVar
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.FinUnram

theorem GlobalTheory.FinUnram.formallyUnramified_of_dual_const : ∀ (K : Type) [Field K] [IsAlgClosed K] (R : Type) [CommRing R] [Algebra K R] [Module.Finite K R], (∀ (φ : R →ₐ[K] DualNumber K) (r : R), (φ r).snd = 0) → Algebra.FormallyUnramified K R := by sorry
