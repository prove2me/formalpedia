-- Prove2me | Theorems.hex_79.hex_92.Thm_P2M_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mul__c667a0d42aad
-- name    : P2M_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mul__c667a0d42aad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:53:28.377557+00:00
-- url     : https://prove2.me/theorems/7992d70f-cf76-5dbc-86b2-f20432f2b012
-- title:
--   P2 M Formalism L2 SG Pf fibre Counting Data div mul mul  c667a0d42aad: P2 M Formalism L2 SG Pf fibre Counting Data div mul mul  c667a0d42aad
-- statement:
--   The P2 M Formalism L2 SG Pf fibre Counting Data div mul mul  c667a0d42aad construction uses the P2 M Formalism L2 SG Pf fibre Counting Data div mul mul  c667a0d42aad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FibreCountingDataMore.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FibreCountingDataMore.lean#L20-L21

import Mathlib
import Definitions.hex_ba.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataTer
import Definitions.hex_b6.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.fibreCountingData
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.G5
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K

theorem P2M_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mul__c667a0d42aad {x y z : K} (hz : z ≠ 0) : x / z * (z * y) = x * y := by sorry

alias «Formalism».«L2».«SG».«Pf».«fibreCountingData».«div_mul_mul'» := P2M_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mul__c667a0d42aad
