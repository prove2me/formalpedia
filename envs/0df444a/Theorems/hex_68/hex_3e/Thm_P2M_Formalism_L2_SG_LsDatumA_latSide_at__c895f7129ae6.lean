-- Prove2me | Theorems.hex_68.hex_3e.Thm_P2M_Formalism_L2_SG_LsDatumA_latSide_at__c895f7129ae6
-- name    : P2M_Formalism_L2_SG_LsDatumA_latSide_at__c895f7129ae6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:26.40582+00:00
-- url     : https://prove2.me/theorems/683e318c-3fda-5acb-98c5-5fd879c6cd47
-- title:
--   P2 M Formalism L2 SG Ls Datum A lat Side at  c895f7129ae6: P2 M Formalism L2 SG Ls Datum A lat Side at  c895f7129ae6
-- statement:
--   The P2 M Formalism L2 SG Ls Datum A lat Side at  c895f7129ae6 construction uses the P2 M Formalism L2 SG Ls Datum A lat Side at  c895f7129ae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocalCountOfGlue.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocalCountOfGlue.lean#L17-L19

import Mathlib
import Definitions.hex_43.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAFG
import Definitions.hex_e8.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalCountOfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem P2M_Formalism_L2_SG_LsDatumA_latSide_at__c895f7129ae6 (M : Model F E) (r n : ℕ) (hM : M.OK) (hE : GlueEta M r) (hV : GlueConv M r)
    (hP : GenOfPrim M r n) (hR : ClaimR M r n) : LatSide M r n := by sorry

alias «Formalism».«L2».«SG».«LsDatumA».«latSide_at'» := P2M_Formalism_L2_SG_LsDatumA_latSide_at__c895f7129ae6
