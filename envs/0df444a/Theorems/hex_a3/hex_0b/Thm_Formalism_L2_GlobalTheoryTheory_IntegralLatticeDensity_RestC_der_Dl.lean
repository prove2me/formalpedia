-- Prove2me | Theorems.hex_a3.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_Dl
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_Dl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:46.223259+00:00
-- url     : https://prove2.me/theorems/a30bd19f-49a6-5359-9b1c-dd013d8d5e90
-- title:
--   Rest C: der Dl
-- statement:
--   The Rest C construction uses the der Dl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L95-L99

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_Dl (a : Matrix (Fin N') (Fin N) D.host.E) (l : List (Matrix (Fin N') (Fin N) D.host.E)) (F : Ser) :
    der D lam a (Dl lam l F) = Dl lam l (der D lam a F) := by sorry
