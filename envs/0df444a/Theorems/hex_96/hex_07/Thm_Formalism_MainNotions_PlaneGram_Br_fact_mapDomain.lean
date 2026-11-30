-- Prove2me | Theorems.hex_96.hex_07.Thm_Formalism_MainNotions_PlaneGram_Br_fact_mapDomain
-- name    : Formalism.MainNotions.PlaneGram.Br.fact_mapDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:26.787327+00:00
-- url     : https://prove2.me/theorems/9607bb29-b6f1-5486-a8a9-56344b41f5a8
-- title:
--   Br: fact map Domain
-- statement:
--   The Br construction uses the fact map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L18-L20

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

theorem Formalism.MainNotions.PlaneGram.Br.fact_mapDomain (α : σ →₀ ℕ) : fact (α.mapDomain f) = fact α := by sorry
