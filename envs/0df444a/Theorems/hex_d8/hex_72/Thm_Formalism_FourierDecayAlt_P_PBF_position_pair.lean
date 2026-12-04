-- Prove2me | Theorems.hex_d8.hex_72.Thm_Formalism_FourierDecayAlt_P_PBF_position_pair
-- name    : Formalism.FourierDecayAlt.P.PBF.position_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:06:55.152139+00:00
-- url     : https://prove2.me/theorems/d87287e6-e04e-40cb-82ef-3e4e1880280b
-- title:
--   PBF: position pair
-- statement:
--   The PBF construction uses the position pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L475-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L475-L499

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.PBF.position_pair (β : V → V → ℂ) (hβ : ∀ v v', β (-v) v' = -β v v') (QQ : ℂ → M2 (Q.Pr V))
    (w : List C.Letter) : ∀ (ys : List ℝ) (X : Ix (Fin (KB.plusW ys w).length) → V)
    (X' : Ix (Fin (KB.minusW ys w).length) → V),
    ∑ z, β (actP (JL (Lw ys w) * RRw QQ (Ww ys w)) X z) (X' (z ∘ Fin.cast (len_pm ys w))) =
      KB.pairJ (fun x x' => ∑ e, β (actP (RRw QQ (D.positionted w)) x e) (x' e)) ys X X'
  := by sorry
