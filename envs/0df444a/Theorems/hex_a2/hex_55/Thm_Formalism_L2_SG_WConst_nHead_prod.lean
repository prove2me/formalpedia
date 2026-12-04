-- Prove2me | Theorems.hex_a2.hex_55.Thm_Formalism_L2_SG_WConst_nHead_prod
-- name    : Formalism.L2.SG.WConst.nHead_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:49.496524+00:00
-- url     : https://prove2.me/theorems/a2552ab2-2bb1-5be2-9e32-c3e0e3acd179
-- title:
--   WConst: n Head prod
-- statement:
--   The WConst construction uses the n Head prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstB.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstB.lean#L118-L130

import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_ff.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.WConst.nHead_prod : ∀ (b : ℕ) (P : List (ℕ × D.host.E)), (∀ c ∈ P, 1 ≤ c.1) →
    ∏ v : InfinitePlace X.B.I.F, nHead X v b ((Formalism.L2.SG.DataInst.signAux D.R.rS b P).map Prod.swap) =
      (Formalism.L2.SG.DataInst.gNorm D)⁻¹ ^ eSum D.R.rS b P *
        Formalism.L2.SG.DataInst.blockWeightPhi (D := D) (D.R.rS + 1) b P ^ 2
  := by sorry
