-- Prove2me | Theorems.hex_6d.hex_cf.Thm_Formalism_L2_SG_Pf_posSemidef_of_hasSum
-- name    : Formalism.L2.SG.Pf.posSemidef_of_hasSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:40:34.114756+00:00
-- url     : https://prove2.me/theorems/6dcf3236-2263-54b8-bf41-251cb1376051
-- title:
--   Pf: pos Semidef of has Sum
-- statement:
--   The Pf construction uses the pos Semidef of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L18-L42

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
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
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.posSemidef_of_hasSum {ι J : Type*} [Fintype ι] (f : J → ι → ℂ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (K : Matrix ι ι ℂ) (hK : ∀ x y, HasSum (fun j => (b j : ℂ) * f j x * star (f j y)) (K x y)) : K.PosSemidef := by sorry
