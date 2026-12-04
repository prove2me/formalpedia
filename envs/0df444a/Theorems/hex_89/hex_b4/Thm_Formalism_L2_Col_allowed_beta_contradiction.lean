-- Prove2me | Theorems.hex_89.hex_b4.Thm_Formalism_L2_Col_allowed_beta_contradiction
-- name    : Formalism.L2.Col.allowed_beta_contradiction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:23.961266+00:00
-- url     : https://prove2.me/theorems/89b407b0-5205-5bbb-b854-5f0963c0b67e
-- title:
--   Col: allowed beta contradiction
-- statement:
--   The Col construction uses the allowed beta contradiction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L266-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L266-L272

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem Formalism.L2.Col.allowed_beta_contradiction {k₀ m t rS N p p' : ℕ} (hm : m = 2 * rS + 2) (hall : ocbAllow k₀ m t N p p')
    (hlt : betaExponentOfRanks k₀ rS (k₀ + m - 1) t p' < betaExponentOfRanks k₀ rS (k₀ + m - 1) t p) : False := by sorry
