-- Prove2me | Theorems.hex_5d.hex_65.Thm_Formalism_FourierDecayAlt_P_PBL_cs_upL
-- name    : Formalism.FourierDecayAlt.P.PBL.cs_upL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:28.158443+00:00
-- url     : https://prove2.me/theorems/5d65029c-826f-5de2-8455-b5237e46008e
-- title:
--   PBL: cs up L
-- statement:
--   The PBL construction uses the cs up L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CWConsPlus.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CWConsPlus.lean#L23-L30

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_59.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CWConsPlus
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBL.cs_upL (x0 q0 : ℂ → ℂ) : ∀ (L : List (Letter ℂ (Fin n))) (E : Ix (Fin (n + 1))),
    Fr.cs x0 q0 (L.map PBF.upL) E = Fr.cs x0 q0 L (fun a => E a.succ)
  := by sorry
