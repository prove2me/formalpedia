-- Prove2me | Theorems.hex_ae.hex_4d.Thm_Formalism_L2_Indef_Tree_size_arith
-- name    : Formalism.L2.Indef.Tree.size_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:21:56.775449+00:00
-- url     : https://prove2.me/theorems/ae4d95ea-b13c-561f-8758-261b8e4a0eac
-- title:
--   Tree: size arith
-- statement:
--   The Tree construction uses the size arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L243-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L243-L397

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
set_option maxHeartbeats 4000000

theorem Formalism.L2.Indef.Tree.size_arith (f k m N L PPF Bw C b lx Sg cs np Rp lg l1 l2 l3 EM hI FP Arch Del T : ℝ)
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hfk : f ≤ k) (hrN : k + m - 1 ≤ N) (hb : 1 ≤ b) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hSg0 : 0 ≤ Sg) (hSg : Sg ≤ 2 * PPF) (hcs0 : 0 ≤ cs) (hcs : cs ≤ 45 * f * L) (hlx : lx ≤ 2 * L)
    (hnp0 : 0 ≤ np) (hnp : np ≤ 2 * m * (k + m - 1)) (hRp0 : 0 ≤ Rp) (hRp : Rp ≤ C * m * N ^ 3 * b)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ 4 * L) (hl1 : l1 ≤ 1 + L) (hl2 : l2 ≤ C * L + 1 + L) (hl3 : l3 ≤ 1 + L + C * L)
    (hBw0 : 0 ≤ Bw) (hBw : Bw ≤ C * b)
    (hEM : EM = 4 * f * np * Rp * lg)
    (hIP : hI = C * f * m * N * b * L + C * m ^ 2 * N ^ 2 * Sg + 3 * C * f * m * N ^ 2 * L)
    (hFP : FP = C * f * b * N * m * (m * L + m * Sg) + C * f * m ^ 2 * N ^ 2 * (L + Sg) * b)
    (hDel : Del = C * f * (2 * N) * l1 + C * f * (2 * N) * Bw * L + C * f * (2 * N) ^ 2 * Bw * cs)
    (hArch : Arch = C * f * (2 * N) * Bw * (L + l2) + C * f * N ^ 2 * (L + l3) + C * N ^ 2 * cs)
    (hT : T = C * f * b * (L + lx)) :
    EM + hI + 2 * (m ^ 2 * (2 * (2 + 8 * N) * max (Arch + 6 * Del) T + 10 * N * T + 2 * N + 6 * Del + 4 * m * Sg) +
      FP / 2) ≤ 100000 * C ^ 3 * f * m ^ 2 * N ^ 2 * ((k + m - 1) * N * L + PPF) * b := by sorry
