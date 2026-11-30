-- Prove2me | Theorems.hex_83.hex_59.Thm_Formalism_L2_SG_SupportG_supportClosure_inhabited
-- name    : Formalism.L2.SG.SupportG.supportClosure_inhabited
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:17.548245+00:00
-- url     : https://prove2.me/theorems/8359ef14-37e4-5951-8b7c-a64b1dd978c7
-- title:
--   Support G: support Closure inhabited
-- statement:
--   The Support G construction uses the support Closure inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L58-L70

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.SupportG.supportClosure_inhabited : ∃ (v : Fin 2 → Fin 2 → ℂ) (n : Fin 2 → ℝ), n 0 ≠ n 1 ∧ (∀ x, 0 < n x) ∧
    (∀ θ x y, v θ x ≠ 0 → v θ y ≠ 0 → n x = n y) ∧ v 0 0 ≠ 0 ∧ v 1 1 ≠ 0 := by sorry
