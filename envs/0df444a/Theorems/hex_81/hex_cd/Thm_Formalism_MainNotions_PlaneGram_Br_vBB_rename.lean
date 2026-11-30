-- Prove2me | Theorems.hex_81.hex_cd.Thm_Formalism_MainNotions_PlaneGram_Br_vBB_rename
-- name    : Formalism.MainNotions.PlaneGram.Br.vBB_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:01.302375+00:00
-- url     : https://prove2.me/theorems/81cd2680-d6ef-5088-b036-9c5eec3d2904
-- title:
--   Br: v BB rename
-- statement:
--   The Br construction uses the v BB rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L33-L38

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {K : Type} [Field K] {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
include hf

theorem Formalism.MainNotions.PlaneGram.Br.vBB_rename (v : AddValuation K (WithTop ℚ)) (F : MvPolynomial σ K) : vBB v (rename f F) = vBB v F := by sorry
