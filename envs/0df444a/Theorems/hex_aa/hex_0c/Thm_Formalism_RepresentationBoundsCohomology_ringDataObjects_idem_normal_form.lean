-- Prove2me | Theorems.hex_aa.hex_0c.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem_normal_form
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.idem_normal_form
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:06:24.299704+00:00
-- url     : https://prove2.me/theorems/aa0ccde4-b030-407c-af52-952d46de68ab
-- title:
--   ring Data Objects: idem normal form
-- statement:
--   The ring Data Objects construction uses the idem normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/Normal.lean#L30-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/Normal.lean#L30-L70

import Definitions.hex_5b.hex_a0.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CharpolyRevMap
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
variable {O : Type*} [CommRing O] {r : Type} [Fintype r] [DecidableEq r]

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.idem_normal_form [IsLocalRing O] (e : Matrix r r O) (he : IsIdempotentElem e) :
    ∃ (P Q : Matrix r r O) (d : r → O), (∀ j, d j = 0 ∨ d j = 1) ∧ P * Q = 1 ∧ Q * P = 1 ∧
      e = P * Matrix.diagonal d * Q := by sorry
