-- Prove2me | Theorems.hex_77.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_hT_aaLb_mem
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.hT_aaLb_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:08.518391+00:00
-- url     : https://prove2.me/theorems/77e8ab1a-1a4d-5343-a858-09d74ddec91e
-- title:
--   Lat A: h T aa Lb mem
-- statement:
--   The Lat A construction uses the h T aa Lb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/HTAaLbMem.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/HTAaLbMem.lean#L92-L108

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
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
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
variable (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.hT_aaLb_mem {b : Fin D.R.rS} {y : (VS D).V} (hy : y ∈ aaLb X b) {w : (VS D).V} (hw : w ∈ X.Lb) :
    (VS D).hT y w ∈ aaD D b := by sorry
