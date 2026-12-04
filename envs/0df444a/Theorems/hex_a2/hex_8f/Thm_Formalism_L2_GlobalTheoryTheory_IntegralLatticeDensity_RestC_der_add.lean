-- Prove2me | Theorems.hex_a2.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_add
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:10:59.159068+00:00
-- url     : https://prove2.me/theorems/a28f08d1-d31d-5414-9e30-25c1ff3aef38
-- title:
--   Rest C: der add
-- statement:
--   The Rest C construction uses the der add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L50-L52

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_db.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_add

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_add (y : Matrix (Fin N') (Fin N) D.host.E) (F G : Ser) :
    der D lam y (F + G) = der D lam y F + der D lam y G := by sorry
