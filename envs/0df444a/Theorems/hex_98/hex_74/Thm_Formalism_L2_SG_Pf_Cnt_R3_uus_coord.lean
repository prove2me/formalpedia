-- Prove2me | Theorems.hex_98.hex_74.Thm_Formalism_L2_SG_Pf_Cnt_R3_uus_coord
-- name    : Formalism.L2.SG.Pf.Cnt.R3.uus_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:44.302081+00:00
-- url     : https://prove2.me/theorems/98745e9e-2684-51b0-adab-4ccf5b87fa7e
-- title:
--   R3: uus coord
-- statement:
--   The R3 construction uses the uus coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L200-L210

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

theorem Formalism.L2.SG.Pf.Cnt.R3.uus_coord {v : (VS D).V} (hv : v ∈ UUS D F0 F') : ∃ x1 ∈ XS D F0, ∃ o : 𝓞 D.host.E,
    ∃ x2 ∈ XS D F'.fl, ∃ o' : 𝓞 D.host.E,
      v = x1 + algebraMap (𝓞 D.host.E) D.host.E o • F0.z + (x2 + algebraMap (𝓞 D.host.E) D.host.E o' • F'.fl.z) := by sorry
