-- Prove2me | Theorems.hex_d2.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_iff
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:04:29.91849+00:00
-- url     : https://prove2.me/theorems/d23049aa-8fc0-5256-a53b-0109e7371c77
-- title:
--   Rest C: jets Int iff
-- statement:
--   The Rest C construction uses the jets Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L107-L119

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_iff (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)) (F : Ser) :
    JetsInt D lam Y F ↔ ∀ l : List (Matrix (Fin N') (Fin N) D.host.E), (∀ y ∈ l, y ∈ Y) →
      IsIntP (MvPowerSeries.constantCoeff (Dl lam l F)) := by sorry
