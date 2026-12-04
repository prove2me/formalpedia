-- Prove2me | Theorems.hex_66.hex_c2.Thm_PositivityTheory_RgHe_Dec_smoothOnH_neg
-- name    : PositivityTheory.RgHe.Dec.smoothOnH_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:34:59.343309+00:00
-- url     : https://prove2.me/theorems/66c2cde0-922b-5a43-8589-55b317fae1e6
-- title:
--   Dec: smooth On H neg
-- statement:
--   The Dec construction uses the smooth On H neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/FlipDec.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/FlipDec.lean#L19-L25

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {m : ℕ}

theorem PositivityTheory.RgHe.Dec.smoothOnH_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (J : Matrix (Fin m) (Fin m) ℂ)
    (f : Matrix (Fin m) (Fin m) ℂ → E) : PI.PhMeasCore.SmoothOnH (-J) f ↔ PI.PhMeasCore.SmoothOnH J f := by sorry
