-- Prove2me | Theorems.hex_7b.hex_40.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_low_Px
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.det_low_Px
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:38.944469+00:00
-- url     : https://prove2.me/theorems/7b404f4b-5243-5354-a47e-1087cb039725
-- title:
--   Germ Rate Split: det low Px
-- statement:
--   The Germ Rate Split construction uses the det low Px property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L343-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L343-L346

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.GermRateSplit.det_low_Px (H : C.LPt) (n : ℕ) (r : ℕ) (hr : D.ptSize H + n + 1 = r + 1) (t c : ℂ) :
    (D.ptMatN (H ++ [(n, t), (1, c)]) r).det = (D.ptMatN H (D.ptSize H)).det * (t ^ n * (G.wMat n).det) := by sorry
