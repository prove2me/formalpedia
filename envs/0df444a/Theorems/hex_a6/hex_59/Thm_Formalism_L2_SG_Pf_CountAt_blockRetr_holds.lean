-- Prove2me | Theorems.hex_a6.hex_59.Thm_Formalism_L2_SG_Pf_CountAt_blockRetr_holds
-- name    : Formalism.L2.SG.Pf.CountAt.blockRetr_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:19:39.615356+00:00
-- url     : https://prove2.me/theorems/a659d04a-b960-529a-9bbd-72401be8668b
-- title:
--   Count At: block Retr holds
-- statement:
--   The Count At construction uses the block Retr holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L368-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L368-L387

import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_36.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockCounting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.ProdE Formalism.L2.SG.Pf.ProdEP2Cut Formalism.L2.SG.Pf.BlockCounting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
variable {p}
variable (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1))

theorem Formalism.L2.SG.Pf.CountAt.blockRetr_holds : BlockRetr M p a := by sorry
