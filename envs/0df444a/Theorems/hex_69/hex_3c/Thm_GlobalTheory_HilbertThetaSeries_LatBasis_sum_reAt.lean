-- Prove2me | Theorems.hex_69.hex_3c.Thm_GlobalTheory_HilbertThetaSeries_LatBasis_sum_reAt
-- name    : GlobalTheory.HilbertThetaSeries.LatBasis.sum_reAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:12:57.001138+00:00
-- url     : https://prove2.me/theorems/693c9175-b484-5954-834c-9de6f3204cd1
-- title:
--   Lat Basis: sum re At
-- statement:
--   The Lat Basis construction uses the sum re At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L30-L36

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_bd.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRealMatrixForLatticeAndDualWithDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LatBasis
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.LatBasis.sum_reAt (x : F) : ∑ v, reAt v x = ((Algebra.trace ℚ F x : ℚ) : ℝ) := by sorry
