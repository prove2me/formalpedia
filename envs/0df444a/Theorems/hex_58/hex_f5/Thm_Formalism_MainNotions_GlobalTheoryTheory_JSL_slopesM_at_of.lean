-- Prove2me | Theorems.hex_58.hex_f5.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_slopesM_at_of
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JSL.slopesM_at_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:53.200622+00:00
-- url     : https://prove2.me/theorems/58f5b845-0472-5b5d-89a6-c1f1925f197e
-- title:
--   JSL: slopes M at of
-- statement:
--   The JSL construction uses the slopes M at of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1518-L1589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1518-L1589

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JSL.slopesM_at_of (D : D7) (L : SizeData₂ D) (Cn C5 C6 cL Cc : ℝ)
    (h5 : flipTwoThree.Conclusion5 D Cn C5 L.sc.x) (h6 : flipTwoThree.Conclusion6 D Cn C6 L.sc.x)
    (hN : NumsL D L Cn cL) (hW : WtsL D L Cn) (CV : ∀ u, flipTwoThree.ColVal D u)
    (hcL : 0 ≤ cL) (hCc : 0 ≤ Cc)
    (hT : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ Cc * D.R.m * L.sc.L)
    (hk : Real.log (D.R.k : ℝ) ≤ 5 * Real.log L.sc.x)
    (hfkB : (D.R.f : ℝ) * D.R.k * (L.sc.b' + L.Sc) ≤ D.host.TT.card * L.sc.a)
    (hfk2 : (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 ≤ D.host.TT.card * L.sc.a) :
    SlopesM_at L (2 * Cc + max (max C5 C6) 0 * (12 + Cc + cL)) := by sorry
