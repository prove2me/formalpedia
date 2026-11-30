-- Prove2me | Theorems.hex_9b.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBF_blockMulVec_cast
-- name    : Formalism.FourierDecayAlt.P.PBF.blockMulVec_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:00:31.602054+00:00
-- url     : https://prove2.me/theorems/9bfa3ba5-018d-4d23-a702-a1825e6c9678
-- title:
--   PBF: block Mul Vec cast
-- statement:
--   The PBF construction uses the block Mul Vec cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L572-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L572-L577

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem Formalism.FourierDecayAlt.P.PBF.blockMulVec_cast (QQ : ℂ → M2 (Q.Pr V)) {n m : ℕ} (h : n = m) (u : List (Letter ℂ (Fin n)))
    (X : Ix (Fin n) → V) :
    actP (RRw QQ (u.map (castL h))) (fun z => X (z ∘ Fin.cast h)) = fun z => actP (RRw QQ u) X (z ∘ Fin.cast h) := by sorry
