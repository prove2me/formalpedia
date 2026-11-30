-- Prove2me | Theorems.hex_5c.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_three
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_three
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:54:49.292163+00:00
-- url     : https://prove2.me/theorems/5cfaa6dc-4bde-5547-b476-731041aff0fa
-- title:
--   Pf: ea three
-- statement:
--   The Pf construction uses the ea three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean#L44-L47

import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Definitions.hex_93.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_three (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hE : ea_RestSExpV X) (h1 : SeriesGaussValuationFirst X)
    (h2 : SeriesGaussValuationSecond X) (h3 : ea_RestKerB X) : EntryBoundOfHypotheses X Y D ∧ PlacewiseLowerBoundEvenShift X Y D ∧ RestBU X Y D := by sorry
