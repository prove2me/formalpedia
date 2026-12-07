-- Prove2me | Theorems.hex_90.hex_da.Thm_GlobalTheory_T_slopeLowerBound_topLattice_offHypersurface
-- name    : GlobalTheory.T.slopeLowerBound_topLattice_offHypersurface
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:12:35.297714+00:00
-- url     : https://prove2.me/theorems/90da7b1e-68f6-5851-a7ca-2532d3cc3e88
-- title:
--   T: slope Lower Bound top Lattice off Hypersurface
-- statement:
--   The T construction uses the slope Lower Bound top Lattice off Hypersurface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurfaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurfaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurface
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_d4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurfaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.slopeLowerBound_topLattice_offHypersurface : SlopeBound := by sorry
