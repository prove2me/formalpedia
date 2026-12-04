-- Prove2me | Theorems.hex_9e.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_Cnt_densAll_of__327d29c17f2f
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_densAll_of__327d29c17f2f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:54.722017+00:00
-- url     : https://prove2.me/theorems/9e7b2a89-1390-5be1-b2f4-f35931614484
-- title:
--   P2 M Formalism L2 SG Pf Cnt dens All of  327d29c17f2f: P2 M Formalism L2 SG Pf Cnt dens All of  327d29c17f2f
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt dens All of  327d29c17f2f construction uses the P2 M Formalism L2 SG Pf Cnt dens All of  327d29c17f2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/AbsNormSmallFinite.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/AbsNormSmallFinite.lean#L104-L105

import Mathlib
import Definitions.hex_3f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensProdValOf
import Definitions.hex_31.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DensLoc
import Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AbsNormSmallFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_Cnt_densAll_of__327d29c17f2f (h1 : LocSelfDual) (h2 : GaPlusDiag) (h3 : NotIntDens) (h5 : DensProdVal) : DensAll := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«densAll_of'» := P2M_Formalism_L2_SG_Pf_Cnt_densAll_of__327d29c17f2f
