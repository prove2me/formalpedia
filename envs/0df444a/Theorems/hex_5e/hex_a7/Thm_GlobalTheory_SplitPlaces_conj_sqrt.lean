-- Prove2me | Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SplitPlaces_conj_sqrt
-- name    : GlobalTheory.SplitPlaces.conj_sqrt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:29:51.242998+00:00
-- url     : https://prove2.me/theorems/5ea76805-2ddd-403d-905d-1f9315710763
-- title:
--   Split Places: conj sqrt
-- statement:
--   The Split Places construction uses the conj sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPrimeImpliesPlacesSplit.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPrimeImpliesPlacesSplit.lean#L17-L18

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjSqrt
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplit
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_03.hex_fe.Thm_GlobalTheory_SplitRowProbe_conj_sqrt
import Theorems.hex_c1.hex_59.Thm_UpperTheory_Reformulated_B_Rc9_conj_sqrt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitPlaces
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.SplitPlaces.conj_sqrt : H.conj (H.sqd) = -H.sqd := by sorry
