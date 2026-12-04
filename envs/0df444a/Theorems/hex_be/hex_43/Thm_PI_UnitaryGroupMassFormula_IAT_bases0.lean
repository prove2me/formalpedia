-- Prove2me | Theorems.hex_be.hex_43.Thm_PI_UnitaryGroupMassFormula_IAT_bases0
-- name    : PI.UnitaryGroupMassFormula.IAT.bases0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:31.848228+00:00
-- url     : https://prove2.me/theorems/be43bb88-ebbf-5986-a94e-4bdf0cdd4575
-- title:
--   IAT: bases0
-- statement:
--   The IAT construction uses the bases0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L39-L55

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.bases0 (T : Forms0 D u) (c : (D.mem u).C.cls 0) :
    (∃ B : GL (Fin (D.R.N 0)) D.host.E, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B) ∧
    ∀ v, ∃ B' : GL (Fin (D.R.N 0)) D.host.E,
      IsLocBasis (D.mem u).A.T (Lk T.atT 0 (Nat.zero_le _) v c : Set _) B' := by sorry
