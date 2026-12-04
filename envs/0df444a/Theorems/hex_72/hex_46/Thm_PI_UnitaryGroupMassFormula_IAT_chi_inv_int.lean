-- Prove2me | Theorems.hex_72.hex_46.Thm_PI_UnitaryGroupMassFormula_IAT_chi_inv_int
-- name    : PI.UnitaryGroupMassFormula.IAT.chi_inv_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:33.682024+00:00
-- url     : https://prove2.me/theorems/72461fa8-5832-5144-b0b9-33efadd19c43
-- title:
--   IAT: chi inv int
-- statement:
--   The IAT construction uses the chi inv int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L73-L83

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.chi_inv_int (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) (w : D.what₂.places.Pl) (κ : T.cls0.lev.U) :
    ∃ r ∈ intW D.what₂.places w, D.what₂.embLL r = ((((T.cls0.lev.chi κ)⁻¹ : ℂˣ)) : ℂ) := by sorry
