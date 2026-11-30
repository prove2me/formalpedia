-- Prove2me | Theorems.hex_a0.hex_73.Thm_Formalism_L2_SG_Pf_NcX_IntWittPf_lamAE
-- name    : Formalism.L2.SG.Pf.NcX.IntWittPf.lamAE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:40.936411+00:00
-- url     : https://prove2.me/theorems/a0737afb-b590-5e29-9a1b-96c0b57f1ee0
-- title:
--   Int Witt Pf: lam AE
-- statement:
--   The Int Witt Pf construction uses the lam AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LamAEAlt.lean#L12-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LamAEAlt.lean#L12-L166

import Mathlib
import Definitions.hex_ad.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittLam
import Definitions.hex_ea.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LamAEAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Formalism.L2.SG.Pf.NcX.KfOrbPf
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcX.IntWittPf.lamAE : LamAE := by sorry
