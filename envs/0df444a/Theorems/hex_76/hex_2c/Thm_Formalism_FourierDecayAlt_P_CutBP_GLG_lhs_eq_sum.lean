-- Prove2me | Theorems.hex_76.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_lhs_eq_sum
-- name    : Formalism.FourierDecayAlt.P.CutBP.GLG.lhs_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:51:22.300497+00:00
-- url     : https://prove2.me/theorems/762c6ab1-6090-5da4-a8d6-312e115bb6d9
-- title:
--   GLG: lhs eq sum
-- statement:
--   The GLG construction uses the lhs eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGerm.lean#L239-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGerm.lean#L239-L251

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_91.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGermW
import Definitions.hex_f4.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGerm
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
open Formalism.FourierDecayAlt.P.CutBP.GLG

theorem Formalism.FourierDecayAlt.P.CutBP.GLG.lhs_eq_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ) (h : C.LPt) (Vec : C.LPt → H)
    (x Dv : ℂ) :
    ((((Real.pi ^ (m + 2 - 1))⁻¹ * ‖x‖ ^ (m + 2 - 1) : ℝ) : ℂ) •
        Vec (h ++ [(m + 2 - 1, x⁻¹), (1, x ^ (m + 2 - 1) * Dv)])) -
      ∑ z ∈ G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * Dv),
        G.psi (-U.betaU) (((m + 2 : ℕ) : ℂ) * z * x) •
          (((((m + 2 : ℕ) : ℝ) * ‖z‖ ^ (m + 2 - 1))⁻¹ : ℝ) : ℂ) • Vec (h ++ [(m + 2, z)]) =
      ∑ j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 3) * Dv)), aC m x j • Vec (PP m h x Dv j) := by sorry
