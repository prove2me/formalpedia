-- Prove2me | Theorems.hex_7e.hex_42.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_pW_f
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.pW_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:00.415598+00:00
-- url     : https://prove2.me/theorems/7e42fb88-e8dc-5152-97bb-ebdb08eff568
-- title:
--   Lat A: p W f
-- statement:
--   The Lat A construction uses the p W f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemHermitianStandardLatticeIffPairingIntegral.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemHermitianStandardLatticeIffPairingIntegral.lean#L57-L59

import Mathlib
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7} (X : HidaSetting D)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.pW_f (b : Fin D.R.rS) : pW X (X.fY b) = 0 := by sorry
