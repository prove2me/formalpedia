-- Prove2me | Theorems.hex_da.hex_51.Thm_Formalism_L2_SG_Pf_exists_mul_eq_of_range_le
-- name    : Formalism.L2.SG.Pf.exists_mul_eq_of_range_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:40:21.443724+00:00
-- url     : https://prove2.me/theorems/da511fee-22a4-5ef9-8cbd-9e5bcad6764c
-- title:
--   Pf: exists mul eq of range le
-- statement:
--   The Pf construction uses the exists mul eq of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L14-L27

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem Formalism.L2.SG.Pf.exists_mul_eq_of_range_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι R)
    (h : LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin) : ∃ G : Matrix ι ι R, M * G = N := by sorry
