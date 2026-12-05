-- Prove2me | Theorems.hex_98.hex_b8.Thm_GlobalTheory_Mem_Col2_CurveLat_not_isIntegral_of_re
-- name    : GlobalTheory.Mem.Col2.CurveLat.not_isIntegral_of_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:56.883478+00:00
-- url     : https://prove2.me/theorems/98b8b6a8-f5bc-55bf-878a-f47b90969a63
-- title:
--   Curve Lat: not is Integral of re
-- statement:
--   The Curve Lat construction uses the not is Integral of re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCurveLattice.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCurveLattice.lean#L64-L73

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.CurveLat

theorem GlobalTheory.Mem.Col2.CurveLat.not_isIntegral_of_re {z : ℂ} (hz : z.re = 1 / 4) : ¬ IsIntegral ℤ z := by sorry
