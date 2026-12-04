-- Prove2me | Theorems.hex_79.hex_48.Thm_PI_UnitaryGroupMassFormula_IAT_unif
-- name    : PI.UnitaryGroupMassFormula.IAT.unif
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:31:29.575254+00:00
-- url     : https://prove2.me/theorems/79483994-2637-589b-ac48-5b266d5ecadd
-- title:
--   IAT: unif
-- statement:
--   The IAT construction uses the unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/UpLatLoc0Of.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/UpLatLoc0Of.lean#L22-L48

import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.unif (A : AtTTied u) (v : (D.mem u).A.vT) (p : 𝓞 D.host.E) (hp : p ∈ A.Pv v) :
    ∃ s : 𝓞 D.host.E, s ∉ A.Pv v ∧ ∃ t : 𝓞 D.host.E, p * s = ((D.mem u).A.T : 𝓞 D.host.E) * t := by sorry
