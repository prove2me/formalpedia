-- Prove2me | Theorems.hex_9d.hex_e5.Thm_PositivityTheory_RgDs_K_rr_adC_mul
-- name    : PositivityTheory.RgDs.K.rr_adC_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:23.410394+00:00
-- url     : https://prove2.me/theorems/9de51ce7-4edf-54cc-bfdb-dda6737aa98f
-- title:
--   K: rr ad C mul
-- statement:
--   The K construction uses the rr ad C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/RhoRepresentations/RhoRep.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/RhoRepresentations/RhoRep.lean#L27-L31

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_RhoRepresentations_RhoRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.K
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem PositivityTheory.RgDs.K.rr_adC_mul (A B : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin n) :
    adC (A * B) p q = ∑ r : Fin n × Fin n, adC B p r * adC A r q := by sorry
