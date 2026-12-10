-- Prove2me | Theorems.hex_8f.hex_be.Thm_GlobalTheory_DegVal_ValInt_isIntegral_of_map_subalgebra
-- name    : GlobalTheory.DegVal.ValInt.isIntegral_of_map_subalgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:00:55.585122+00:00
-- url     : https://prove2.me/theorems/8fbe7c7a-b4d0-5d69-8988-0d433e405792
-- title:
--   Val Int: is Integral of map subalgebra
-- statement:
--   The Val Int construction uses the is Integral of map subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBound.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBound.lean#L42-L53

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_ce.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOneStatement
import Definitions.hex_4e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBound
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DegVal GlobalTheory.DegVal.ValInt

theorem GlobalTheory.DegVal.ValInt.isIntegral_of_map_subalgebra {K R L : Type} [Field K] [CommRing R] [Algebra K R] [CommRing L] [Algebra K L]
    (φ : R →ₐ[K] L) (hφ : Function.Injective φ) (B : Subalgebra K R) (y : R)
    (h : IsIntegral (B.map φ) (φ y)) : IsIntegral B y := by sorry
