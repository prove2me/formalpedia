-- Prove2me | Theorems.hex_7e.hex_6f.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_dg_wI
-- name    : Formalism.L2.SG.Pf.NcReal.JX.EC.dg_wI
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:20:18.544998+00:00
-- url     : https://prove2.me/theorems/7e6f0722-ca75-5439-aeef-2fa7e7688fe5
-- title:
--   EC: dg w I
-- statement:
--   The EC construction uses the dg w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfA.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfA.lean#L33-L34

import Definitions.hex_57.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXEC
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.EC.dg_wI (j : Fin (k + 1)) : dg k r (wI k r j) = r := by sorry
