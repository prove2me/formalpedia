-- Prove2me | Theorems.hex_b1.hex_e1.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__herm_038a7cdbef58
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__herm_038a7cdbef58
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:31.659558+00:00
-- url     : https://prove2.me/theorems/b1e10de4-0327-5155-adc3-bbe401287c0f
-- title:
--   P2 M Formalism L2 SG Pf Cnt R1 gam  herm 038a7cdbef58: P2 M Formalism L2 SG Pf Cnt R1 gam  herm 038a7cdbef58
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R1 gam  herm 038a7cdbef58 construction uses the P2 M Formalism L2 SG Pf Cnt R1 gam  herm 038a7cdbef58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GramComb.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GramComb.lean#L57-L64

import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_85.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GramComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__herm_038a7cdbef58 (N' : ℕ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (a b : Fin (r + 1)) :
    star (Gam' N' Z a b) = Gam' N' Z b a := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R1».«gam'_herm» := P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__herm_038a7cdbef58
