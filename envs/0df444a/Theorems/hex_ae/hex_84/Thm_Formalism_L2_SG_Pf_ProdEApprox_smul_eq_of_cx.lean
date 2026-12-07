-- Prove2me | Theorems.hex_ae.hex_84.Thm_Formalism_L2_SG_Pf_ProdEApprox_smul_eq_of_cx
-- name    : Formalism.L2.SG.Pf.ProdEApprox.smul_eq_of_cx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:18.293886+00:00
-- url     : https://prove2.me/theorems/ae843827-1d90-582d-8ea2-9797769d19db
-- title:
--   Prod EApprox: smul eq of cx
-- statement:
--   The Prod EApprox construction uses the smul eq of cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxModes.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxModes.lean#L16-L26

import Mathlib
import Definitions.hex_86.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxCong
import Definitions.hex_ee.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxModes
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F K : Type*} [Field F] [CommRing K] [Algebra F K] {r : ℕ}

theorem Formalism.L2.SG.Pf.ProdEApprox.smul_eq_of_cx (e : K ≃ₐ[F] F × F) {X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : cx e X = cx e Y) :
    e.symm (1, 0) • X = e.symm (1, 0) • Y := by sorry
