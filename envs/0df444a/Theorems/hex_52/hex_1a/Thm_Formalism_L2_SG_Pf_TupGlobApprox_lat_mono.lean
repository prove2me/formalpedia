-- Prove2me | Theorems.hex_52.hex_1a.Thm_Formalism_L2_SG_Pf_TupGlobApprox_lat_mono
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.lat_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:45.88027+00:00
-- url     : https://prove2.me/theorems/521a4541-4843-5a24-a93a-aa2c32ea2c75
-- title:
--   Tup Glob Approx: lat mono
-- statement:
--   The Tup Glob Approx construction uses the lat mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L41-L43

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_5a.hex_3d.Thm_Formalism_FourierDecayAlt_P_A6x4_lat_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] (I : Subring K)
variable {I}

theorem Formalism.L2.SG.Pf.TupGlobApprox.lat_mono {t c x : K} (ht : t ∈ I) (hx : x ∈ lat I (t * c)) : x ∈ lat I c := by sorry
