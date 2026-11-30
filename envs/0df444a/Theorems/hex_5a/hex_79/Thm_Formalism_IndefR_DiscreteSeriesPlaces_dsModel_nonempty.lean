-- Prove2me | Theorems.hex_5a.hex_79.Thm_Formalism_IndefR_DiscreteSeriesPlaces_dsModel_nonempty
-- name    : Formalism.IndefR.DiscreteSeriesPlaces.dsModel_nonempty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:49:44.843824+00:00
-- url     : https://prove2.me/theorems/5a793ed7-d1d2-5718-88d9-22427249d1dc
-- title:
--   Discrete Series Places: ds Model nonempty
-- statement:
--   The Discrete Series Places construction uses the ds Model nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesPlaces.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesPlaces.lean#L27-L34

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.DiscreteSeriesPlaces.dsModel_nonempty (P : ∀ τ, PlaceDat V S τ) : Nonempty (DSModel V S) := by sorry
