-- Prove2me | Theorems.hex_da.hex_26.Thm_Formalism_L2_SG_Pf_Cnt_R3_mmg_coord
-- name    : Formalism.L2.SG.Pf.Cnt.R3.mmg_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:50.900155+00:00
-- url     : https://prove2.me/theorems/da26aa7e-8c95-54be-9d29-a64a9f73d3b9
-- title:
--   R3: mmg coord
-- statement:
--   The R3 construction uses the mmg coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L186-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L186-L198

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')

theorem Formalism.L2.SG.Pf.Cnt.R3.mmg_coord {v : (VS D).V} (hv : v ∈ MMg D F0 F') : ∃ o1 o2 : Fin (D.R.rS + 1) → 𝓞 D.host.E,
    v = ∑ i, (algebraMap (𝓞 D.host.E) D.host.E (o1 i) -
        algebraMap (𝓞 D.host.E) D.host.E (o2 i) * (((gS D : ℕ) : D.host.E))⁻¹) • F0.fvec i +
      ∑ j, (algebraMap (𝓞 D.host.E) D.host.E (o2 j) * (((gS D : ℕ) : D.host.E))⁻¹) • F'.fl.fvec j := by sorry
