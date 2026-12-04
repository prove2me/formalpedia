-- Prove2me | Theorems.hex_92.hex_0a.Thm_PI_UnitaryGroupMassFormula_IAT_valBc_sum
-- name    : PI.UnitaryGroupMassFormula.IAT.valBc_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:07.073727+00:00
-- url     : https://prove2.me/theorems/920af140-7047-5df6-a3ee-4e2023ad47dc
-- title:
--   IAT: val Bc sum
-- statement:
--   The IAT construction uses the val Bc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntegralityAtFormsOfIncrements.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntegralityAtFormsOfIncrements.lean#L52-L67

import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.valBc_sum (T : Forms0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) {ι : Type}
    (s : Finset ι) (h : ι → (D.mem u).C.Y 0 → ℂ) (hh : ∀ i ∈ s, ValBc T w v c (h i)) :
    ValBc T w v c (∑ i ∈ s, h i) := by sorry
