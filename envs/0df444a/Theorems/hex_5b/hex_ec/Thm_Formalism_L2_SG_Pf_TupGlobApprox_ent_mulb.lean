-- Prove2me | Theorems.hex_5b.hex_ec.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_mulb
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.ent_mulb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:11.897017+00:00
-- url     : https://prove2.me/theorems/5bec9548-5faa-5ef4-92fc-530931c31c43
-- title:
--   Tup Glob Approx: ent mulb
-- statement:
--   The Tup Glob Approx construction uses the ent mulb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L62-L66

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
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
variable {n : ℕ}

theorem Formalism.L2.SG.Pf.TupGlobApprox.ent_mulb {t c : K} {B X : Matrix (Fin n) (Fin n) K} (hB : ∀ i j, t * B i j ∈ I)
    (hX : EntIn (lat I (t * c)) X) : EntIn (lat I c) (X * B) := by sorry
