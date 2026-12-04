-- Prove2me | Theorems.hex_7f.hex_ce.Thm_Formalism_L2_Col_free_point_comp_equiv
-- name    : Formalism.L2.Col.free_point_comp_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:10.617046+00:00
-- url     : https://prove2.me/theorems/7fce38fd-413c-543c-aed5-8d74ef4e81c0
-- title:
--   Col: free point comp equiv
-- statement:
--   The Col construction uses the free point comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L38-L59

import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.free_point_comp_equiv {n' c' n c : ℕ} (y : HomE E n' n) (κ : Sp E n' ≃ₗ[E] Sp E n') (t : Loc.FC n' c' n c → E) :
    Loc.xx1 (y ∘ₗ κ.toLinearMap) t = Loc.xx1 y t ∘ₗ (clL_ext c' κ).toLinearMap := by sorry
