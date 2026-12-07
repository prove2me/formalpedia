-- Prove2me | Theorems.hex_73.hex_64.Thm_GlobalTheory_IwaParab_upper_infGL_mul_finGL
-- name    : GlobalTheory.IwaParab.upper_infGL_mul_finGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:01:23.396353+00:00
-- url     : https://prove2.me/theorems/73645aca-0bac-5722-90d0-1eef2dd9b8c4
-- title:
--   Iwa Parab: upper inf GL mul fin GL
-- statement:
--   The Iwa Parab construction uses the upper inf GL mul fin GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L132-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L132-L145

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IwaParab
open scoped Pointwise

theorem GlobalTheory.IwaParab.upper_infGL_mul_finGL {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    (b : GL (Fin a) (Cinf E)) (hb : (b : Matrix (Fin a) (Fin a) (Cinf E)).BlockTriangular id)
    (c : GL (Fin a) (Af E)) (hc : (c : Matrix (Fin a) (Fin a) (Af E)).BlockTriangular id) :
    ((infGL E a b * finGL E a c : GA E a) : Matrix (Fin a) (Fin a) (Ad E)).BlockTriangular id := by sorry
