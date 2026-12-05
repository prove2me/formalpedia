-- Prove2me | Theorems.hex_59.hex_96.Thm_Formalism_L2_SG_Pf_TupGlobApprox_map3
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.map3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:08:19.13258+00:00
-- url     : https://prove2.me/theorems/59966f8e-5b4f-53a4-b722-327e52c08662
-- title:
--   Tup Glob Approx: map3
-- statement:
--   The Tup Glob Approx construction uses the map3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/P2MemZ2OfMemZ2.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/P2MemZ2OfMemZ2.lean#L11-L12

import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsLoOfIntLow
import Definitions.hex_4a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_P2MemZ2OfMemZ2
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
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel

theorem Formalism.L2.SG.Pf.TupGlobApprox.map3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (A B C : Matrix (Fin n) (Fin n) R) :
    (A * B * C).map f = A.map f * B.map f * C.map f := by sorry
