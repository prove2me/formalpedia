-- Prove2me | Theorems.hex_af.hex_6a.Thm_PI_UnitaryGroupMassFormula_IAT_fnOf_tr
-- name    : PI.UnitaryGroupMassFormula.IAT.fnOf_tr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:36:26.981772+00:00
-- url     : https://prove2.me/theorems/af6a3588-cfb7-5fb2-88c4-e9b092dfba69
-- title:
--   IAT: fn Of tr
-- statement:
--   The IAT construction uses the fn Of tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/RootOfUnityInt.lean#L107-L114

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Theorems.hex_c8.hex_53.Thm_Formalism_L2_Col_fnOf_tr
import Theorems.hex_19.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_embedding_conj_compat
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat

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

theorem PI.UnitaryGroupMassFormula.IAT.fnOf_tr (s : D.what₂.Tau → ℤ) (M : D.what₂.Tau → Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N 0) × Fin (D.R.N 0)) ℂ) (g : GL (Fin (D.R.N 0)) D.host.E)
    (hg : g ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (y : Frames (gramC (gramN D 0 (Nat.zero_le _)) (embT D))) :
    fnOf _ s M P (frameTranslate (embT D) (fun τ x => embedding_conj_compat D τ x) g hg y) =
      fnOf _ s (fun τ => M τ * atInf (embT D) (g : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) τ) P y := by sorry
