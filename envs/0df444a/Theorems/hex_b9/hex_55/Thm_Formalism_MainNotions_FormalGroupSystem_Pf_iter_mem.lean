-- Prove2me | Theorems.hex_b9.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_iter_mem
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.iter_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:18.258787+00:00
-- url     : https://prove2.me/theorems/b955fb0a-6b24-5d3b-9574-9e8cc7985ae7
-- title:
--   Pf: iter mem
-- statement:
--   The Pf construction uses the iter mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L34-L41

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.iter_mem (G : GAtP p) (B : Submodule G.O G.Fn) (hB : ∀ v, ∀ F ∈ B, G.yv v F ∈ B) (v : Fin G.P.nV)
    (m : ℕ) : ∀ x ∈ B, (G.yv v)^[m] x ∈ B := by sorry
