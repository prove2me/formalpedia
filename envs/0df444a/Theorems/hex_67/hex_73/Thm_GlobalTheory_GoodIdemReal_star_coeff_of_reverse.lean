-- Prove2me | Theorems.hex_67.hex_73.Thm_GlobalTheory_GoodIdemReal_star_coeff_of_reverse
-- name    : GlobalTheory.GoodIdemReal.star_coeff_of_reverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:54.95843+00:00
-- url     : https://prove2.me/theorems/67731cd2-4946-557b-8481-22aef864b679
-- title:
--   Good Idem Real: star coeff of reverse
-- statement:
--   The Good Idem Real construction uses the star coeff of reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarCoeffOfEqReverse.lean#L11-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarCoeffOfEqReverse.lean#L11-L102

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarCoeffOfEqReverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.GoodIdemReal
open GlobalTheory.SeriesSupportTest

theorem GlobalTheory.GoodIdemReal.star_coeff_of_reverse : ∀ D : D7, (∀ (k : Fin 2) (f : (ZMod (D.host.g k))[X]), f.Monic → f.coeff 0 ≠ 0 →
      ∀ x, star ((D.ntypes.eSer k f).coeff x) = (D.ntypes.eSer k (C (f.coeff 0)⁻¹ * f.reverse)).coeff x) →
    (∀ γ : G0g D.nd, star (D.ntypes.e0.coeff γ) = D.ntypes.e0.coeff γ) := by sorry
