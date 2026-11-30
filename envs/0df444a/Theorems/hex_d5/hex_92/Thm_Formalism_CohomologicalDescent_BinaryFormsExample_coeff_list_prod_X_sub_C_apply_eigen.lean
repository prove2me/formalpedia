-- Prove2me | Theorems.hex_d5.hex_92.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_coeff_list_prod_X_sub_C_apply_eigen
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.coeff_list_prod_X_sub_C_apply_eigen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:00.446138+00:00
-- url     : https://prove2.me/theorems/d5927057-920e-404f-a718-6cee009f17c7
-- title:
--   Binary Forms Example: coeff list prod X sub C apply eigen
-- statement:
--   The Binary Forms Example construction uses the coeff list prod X sub C apply eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L491-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L491-L512

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.coeff_list_prod_X_sub_C_apply_eigen {K Y : Type*} [CommRing K] [AddCommGroup Y] [Module K Y] (z : Y) :
    ∀ (n : ℕ) (x : Fin n → Module.End K Y) (c : Fin n → ℤ), (∀ j, x j z = (c j : K) • z) → ∀ a,
    (List.ofFn fun j => (X - C (x j) : (Module.End K Y)[X])).prod.coeff a z =
      (((List.ofFn fun j => (X - C (c j) : ℤ[X])).prod.coeff a : ℤ) : K) • z := by sorry
