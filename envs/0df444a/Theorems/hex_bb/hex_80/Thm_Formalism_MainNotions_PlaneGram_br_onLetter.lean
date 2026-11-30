-- Prove2me | Theorems.hex_bb.hex_80.Thm_Formalism_MainNotions_PlaneGram_br_onLetter
-- name    : Formalism.MainNotions.PlaneGram.br_onLetter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:33:28.050467+00:00
-- url     : https://prove2.me/theorems/bb8018b0-5b23-5579-a492-e1954de60d67
-- title:
--   Plane Gram: br on Letter
-- statement:
--   The Plane Gram construction uses the br on Letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L28-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L28-L50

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.br_onLetter {L : Type} {r : ℕ} (i : L) (β : Fin r →₀ ℕ) :
    onLetter i β = Formalism.MainNotions.PlaneGramData.atLetter i (fun a => β a) := by sorry
