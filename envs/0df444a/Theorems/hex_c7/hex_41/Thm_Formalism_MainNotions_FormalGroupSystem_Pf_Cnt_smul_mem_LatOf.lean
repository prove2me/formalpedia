-- Prove2me | Theorems.hex_c7.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_smul_mem_LatOf
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.smul_mem_LatOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:51:51.427059+00:00
-- url     : https://prove2.me/theorems/c7411127-6672-566f-a062-c571d260d195
-- title:
--   Cnt: smul mem Lat Of
-- statement:
--   The Cnt construction uses the smul mem Lat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L69-L75

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.smul_mem_LatOf (h : Res π F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (U : Submodule F (Fin n → F)) : ∀ y ∈ colSpan W g, π • y ∈ LatOf (W := W) g U := by sorry
