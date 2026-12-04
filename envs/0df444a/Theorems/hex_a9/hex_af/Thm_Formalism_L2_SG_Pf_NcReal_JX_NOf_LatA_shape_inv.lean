-- Prove2me | Theorems.hex_a9.hex_af.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_shape_inv
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.shape_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:51.840484+00:00
-- url     : https://prove2.me/theorems/a9af8cd4-7671-5e4b-91eb-e23981e0c3c4
-- title:
--   Lat A: shape inv
-- statement:
--   The Lat A construction uses the shape inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/HTAaLbMem.lean#L119-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/HTAaLbMem.lean#L119-L164

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0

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

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.shape_inv (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (hup : ∀ b a, a < b → X0 b a = 0)
    (hd : ∀ a, X0 a a = 1) (hs : ∀ b a, b < a → X0 b a ∈ aaD D b * (aaD D a)⁻¹) :
    ∀ b a, b < a → X0⁻¹ b a ∈ aaD D b * (aaD D a)⁻¹ := by sorry
