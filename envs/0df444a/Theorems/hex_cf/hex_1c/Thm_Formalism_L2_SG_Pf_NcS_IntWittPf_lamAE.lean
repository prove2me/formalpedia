-- Prove2me | Theorems.hex_cf.hex_1c.Thm_Formalism_L2_SG_Pf_NcS_IntWittPf_lamAE
-- name    : Formalism.L2.SG.Pf.NcS.IntWittPf.lamAE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:31.860899+00:00
-- url     : https://prove2.me/theorems/cf1cdf3a-9301-5605-852d-4c074c3b1f89
-- title:
--   Int Witt Pf: lam AE
-- statement:
--   The Int Witt Pf construction uses the lam AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LamAE.lean#L12-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LamAE.lean#L12-L166

import Mathlib
import Definitions.hex_3b.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittLam
import Definitions.hex_f7.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LamAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcS.IntWittPf.lamAE : LamAE := by sorry
