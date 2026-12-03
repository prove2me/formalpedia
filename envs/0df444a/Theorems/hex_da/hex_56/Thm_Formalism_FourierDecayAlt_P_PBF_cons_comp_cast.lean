-- Prove2me | Theorems.hex_da.hex_56.Thm_Formalism_FourierDecayAlt_P_PBF_cons_comp_cast
-- name    : Formalism.FourierDecayAlt.P.PBF.cons_comp_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:36.22803+00:00
-- url     : https://prove2.me/theorems/da56aa90-25df-58cf-8763-7a27135a1721
-- title:
--   PBF: cons comp cast
-- statement:
--   The PBF construction uses the cons comp cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L412-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L412-L420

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBF.cons_comp_cast {m : ℕ} (h : m + 1 = n + 1) (i : Fin 2) (e : Ix (Fin n)) :
    ((Fin.cons i e : Ix (Fin (n + 1))) ∘ Fin.cast h) =
      (Fin.cons i (e ∘ Fin.cast (Nat.succ_injective h)) : Ix (Fin (m + 1))) := by sorry
