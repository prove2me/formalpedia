-- Prove2me | Theorems.hex_6f.hex_c8.Thm_GlobalTheory_Adelic_projTuple_comb_one_zero
-- name    : GlobalTheory.Adelic.projTuple.comb_one_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:01.318834+00:00
-- url     : https://prove2.me/theorems/6fc8345c-c0b0-502f-bbd1-6e71c760d9b7
-- title:
--   proj Tuple: comb one zero
-- statement:
--   The proj Tuple construction uses the comb one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L62-L66

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
open GlobalTheory.Adelic.projTuple

theorem GlobalTheory.Adelic.projTuple.comb_one_zero : lineBC.comb ![1, 0] = secPull (coord ℚ 1 0) ((projSys ℚ 1).bcFst ℚ) := by sorry
