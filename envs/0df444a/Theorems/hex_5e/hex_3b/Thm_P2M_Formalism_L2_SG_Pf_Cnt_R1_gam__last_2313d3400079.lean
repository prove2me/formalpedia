-- Prove2me | Theorems.hex_5e.hex_3b.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__last_2313d3400079
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__last_2313d3400079
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:18.028152+00:00
-- url     : https://prove2.me/theorems/5e3b8b5c-315a-564a-b0b9-7b4ced94c116
-- title:
--   P2 M Formalism L2 SG Pf Cnt R1 gam  last 2313d3400079: P2 M Formalism L2 SG Pf Cnt R1 gam  last 2313d3400079
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R1 gam  last 2313d3400079 construction uses the P2 M Formalism L2 SG Pf Cnt R1 gam  last 2313d3400079 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DetNeOfTotPos.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DetNeOfTotPos.lean#L43-L48

import Definitions.hex_85.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GramComb
import Definitions.hex_2f.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DetNeOfTotPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)

theorem P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__last_2313d3400079 (N' : ℕ) (Z : MatZ D) :
    Gam' N' Z (Fin.last D.R.rS) (Fin.last D.R.rS) =
      -(N' : D.host.E) * (star (Z⁻¹ (Fin.last D.R.rS) (Fin.last D.R.rS)) * Z⁻¹ (Fin.last D.R.rS) (Fin.last D.R.rS)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R1».«gam'_last» := P2M_Formalism_L2_SG_Pf_Cnt_R1_gam__last_2313d3400079
