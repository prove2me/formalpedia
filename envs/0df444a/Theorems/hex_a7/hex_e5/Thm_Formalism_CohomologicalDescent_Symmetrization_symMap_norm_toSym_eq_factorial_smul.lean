-- Prove2me | Theorems.hex_a7.hex_e5.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_norm_toSym_eq_factorial_smul
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_norm_toSym_eq_factorial_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:56.537136+00:00
-- url     : https://prove2.me/theorems/a7e5a36e-edde-5ac1-9418-4ffd0d0b8fe7
-- title:
--   Symmetrization: sym Map norm to Sym eq factorial smul
-- statement:
--   The Symmetrization construction uses the sym Map norm to Sym eq factorial smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1529-L1532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1529-L1532

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_norm_toSym_eq_factorial_smul (h3 : MuEquivariant) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    S.mu n (NmS k (toSym k z)) = n.factorial • S.mu n z := by sorry
