-- Prove2me | Theorems.hex_a1.hex_60.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___31df43c09a0f
-- name    : P2M_Formalism_L2_SG_Pf_G2_jK___31df43c09a0f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:28:35.444467+00:00
-- url     : https://prove2.me/theorems/a16054f9-4553-51df-9ba2-5597fd94bae3
-- title:
--   P2 M Formalism L2 SG Pf G2 j K   31df43c09a0f: P2 M Formalism L2 SG Pf G2 j K   31df43c09a0f
-- statement:
--   The P2 M Formalism L2 SG Pf G2 j K   31df43c09a0f construction uses the P2 M Formalism L2 SG Pf G2 j K   31df43c09a0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ExistsSubDivMemSP.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ExistsSubDivMemSP.lean#L21-L21

import Mathlib
import Definitions.hex_a4.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SameGenusFix
import Definitions.hex_4b.hex_dd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SpanPowMulLe
import Definitions.hex_cc.hex_6a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLocalData
import Definitions.hex_3a.hex_c4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulOfMemSmulLocF
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_8e.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsSubDivMemSP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K

theorem P2M_Formalism_L2_SG_Pf_G2_jK___31df43c09a0f (t : 𝓞 F) : jK (ι t) = algebraMap F K (t : F) := by sorry

alias «Formalism».«L2».«SG».«Pf».«G2».«jK_ι» := P2M_Formalism_L2_SG_Pf_G2_jK___31df43c09a0f
