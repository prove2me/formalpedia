-- Prove2me | Theorems.hex_88.hex_3d.Thm_Formalism_L2_KerInert_AlgP_dbl_rel
-- name    : Formalism.L2.KerInert.AlgP.dbl_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:41:38.906064+00:00
-- url     : https://prove2.me/theorems/883d97db-8e37-5f28-bb1d-f0d99aee7dd3
-- title:
--   Alg P: dbl rel
-- statement:
--   The Alg P construction uses the dbl rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L249-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L249-L263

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

theorem Formalism.L2.KerInert.AlgP.dbl_rel (L : PeriodPair) (Q : ℂ) (hQ : Q ∉ L.lattice) :
    opU L (Q + Q) (sgStar L) 0 = -L.derivWeierstrassP Q * opU L Q (sgStar L) 0 ^ 4 ∧
    deriv (opU L (Q + Q) (sgStar L)) 0 = opU L Q (sgStar L) 0 ^ 2 *
      (-L.derivWeierstrassP Q * (2 * opU L Q (sgStar L) 0 * deriv (opU L Q (sgStar L)) 0) -
        (6 * L.weierstrassP Q ^ 2 - L.g₂ / 2) / 2 * opU L Q (sgStar L) 0 ^ 2) := by sorry
