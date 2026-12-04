-- Prove2me | Theorems.hex_64.hex_c6.Thm_Formalism_L2_SG_KappaOffDiagonal_labFacts_conc
-- name    : Formalism.L2.SG.KappaOffDiagonal.labFacts_conc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:08:10.469749+00:00
-- url     : https://prove2.me/theorems/64c63279-7e2b-5547-9956-a6d7b3294ead
-- title:
--   Kappa Off Diagonal: lab Facts conc
-- statement:
--   The Kappa Off Diagonal construction uses the lab Facts conc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanCosetSumLe.lean#L169-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanCosetSumLe.lean#L169-L184

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
import Definitions.hex_a2.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeSumBound
import Definitions.hex_10.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanCosetSumLe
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.KTwoCosetCount Formalism.MainNotions.MinorIntegralityTorus
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u : D.what₂.Word}

theorem Formalism.L2.SG.KappaOffDiagonal.labFacts_conc (t : GTu Y u) :
    (∀ l, IsIntegral ℤ (labT t l)) ∧ (∀ l, jT t < l → labT t l = 0) ∧ labT t 0 = 1 := by sorry
