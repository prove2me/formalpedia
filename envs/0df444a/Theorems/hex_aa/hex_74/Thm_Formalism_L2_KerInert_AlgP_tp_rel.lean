-- Prove2me | Theorems.hex_aa.hex_74.Thm_Formalism_L2_KerInert_AlgP_tp_rel
-- name    : Formalism.L2.KerInert.AlgP.tp_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:46.495287+00:00
-- url     : https://prove2.me/theorems/aa7458e4-a1ea-5a79-85b5-21de3163672d
-- title:
--   Alg P: tp rel
-- statement:
--   The Alg P construction uses the tp rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L233-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L233-L247

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F

theorem Formalism.L2.KerInert.AlgP.tp_rel (L : PeriodPair) (P Q : ℂ) (hQ : Q ∉ L.lattice) (hP : P ∉ L.lattice) :
    opU L (P + Q) (sgStar L) 0 * opU L (P - Q) (sgStar L) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP P) * opU L P (sgStar L) 0 ^ 2) ∧
    deriv (opU L (P + Q) (sgStar L)) 0 * opU L (P - Q) (sgStar L) 0 +
      opU L (P + Q) (sgStar L) 0 * deriv (opU L (P - Q) (sgStar L)) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP P) *
        (2 * opU L P (sgStar L) 0 * deriv (opU L P (sgStar L)) 0) -
          L.derivWeierstrassP P * opU L P (sgStar L) 0 ^ 2) := by sorry
