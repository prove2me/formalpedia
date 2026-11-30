-- Prove2me | Theorems.hex_7f.hex_7a.Thm_Formalism_FourierDecayAlt_P_PBF_Lw_getElem
-- name    : Formalism.FourierDecayAlt.P.PBF.Lw_getElem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:38:35.563797+00:00
-- url     : https://prove2.me/theorems/7f7a037a-6b1a-5620-a3ad-ad6234ce2281
-- title:
--   PBF: Lw get Elem
-- statement:
--   The PBF construction uses the Lw get Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L594-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L594-L598

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at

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

theorem Formalism.FourierDecayAlt.P.PBF.Lw_getElem (ys : List ℝ) (w : List C.Letter) (i : ℕ) (h : i < (Lw ys w).length) :
    (Lw ys w)[i] = ⟨true, ⟨i, by rw [len_plusW]; rw [Lw_length] at h; omega⟩,
      ((ys[i]'(by rwa [Lw_length] at h) : ℝ) : ℂ)⟩ := by sorry
