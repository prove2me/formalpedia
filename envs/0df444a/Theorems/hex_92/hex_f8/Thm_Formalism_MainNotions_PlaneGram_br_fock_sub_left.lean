-- Prove2me | Theorems.hex_92.hex_f8.Thm_Formalism_MainNotions_PlaneGram_br_fock_sub_left
-- name    : Formalism.MainNotions.PlaneGram.br_fock_sub_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:17.13837+00:00
-- url     : https://prove2.me/theorems/92f8c186-a3db-515d-9c5d-96bab99b9e40
-- title:
--   Plane Gram: br fock sub left
-- statement:
--   The Plane Gram construction uses the br fock sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L123-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L123-L130

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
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
open Formalism.MainNotions.G
variable {K : Type} [Field K]

theorem Formalism.MainNotions.PlaneGram.br_fock_sub_left {σ : Type} (F F' G : MvPolynomial σ K) :
    Formalism.MainNotions.G.fock (F - F') G = Formalism.MainNotions.G.fock F G - Formalism.MainNotions.G.fock F' G := by sorry
