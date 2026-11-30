-- Prove2me | Theorems.hex_a2.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_nums_of_params
-- name    : Formalism.MainNotions.flipTwoThree.nums_of_params
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:35.038249+00:00
-- url     : https://prove2.me/theorems/a2a50f2b-aa8e-46c8-b595-d65c29c9760c
-- title:
--   flip Two Three: nums of params
-- statement:
--   The flip Two Three construction uses the nums of params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L526-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L526-L578

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.nums_of_params {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (Cn cL Cc : ℝ) (hcL : 3 ≤ cL) (hCc : 0 ≤ Cc)
    (hCn1 : 1 ≤ Cn) (hCnc : Cc ≤ Cn) (hCnY : P.CYL + 1 ≤ Cn)
    (hx : 4 ≤ L.sc.x) (hX : L.sc.x ≤ L.sc.X') (hlx : 7 * Real.log L.sc.x ≤ L.sc.L)
    (hn3 : (3 : ℝ) ≤ D.R.n) (hln : Real.log D.R.n ≤ 3 * Real.log L.sc.x)
    (hq : Real.log D.host.q ≤ L.sc.L) (hd : Real.log D.host.d ≤ L.sc.L)
    (hrd : D.host.rdE ≤ 2 * (D.R.n : ℝ) ^ 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d))
    (hdl : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps)
    (hmL : L.sc.L ≤ D.R.m) (hmK : cL + Cc + 6 * Cn + 9 ≤ D.R.m)
    (u : D.what₂.Word) (hT : Real.log ((D.mem u).A.T : ℝ) ≤ Cc * D.R.m * L.sc.L) :
    Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn L.sc.x L.sc.b (cL * L.sc.L) L.sc.b' L.Sc L.etaSz := by sorry
