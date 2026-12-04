-- Prove2me | Theorems.hex_82.hex_85.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_std_Px
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.std_Px
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:51.064598+00:00
-- url     : https://prove2.me/theorems/82854fdc-2d67-5c4b-8bf9-c3d0ab15d322
-- title:
--   Germ Rate Split: std Px
-- statement:
--   The Germ Rate Split construction uses the std Px property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L16-L30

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.GermRateSplit.std_Px (S : C.HidaSetting E Wp Wq) (s : ℕ) (hs : 2 ≤ s) (h : C.LPt) (hsz : D.ptSize h + s = S.G.r + 1)
    (t c : ℂ) : PBL.stdS S (h ++ [(s - 1, t), (1, c)]) = PBL.stdS S h ++ [(s - 1, lam1 S s * t), (1, c)] := by sorry
