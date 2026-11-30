-- Prove2me | Theorems.hex_a2.hex_32.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_last_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_last_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:37:21.159048+00:00
-- url     : https://prove2.me/theorems/a2321b99-3937-5e63-9390-8c4f33debe2e
-- title:
--   Symmetrization: jucys Murphy last eq
-- statement:
--   The Symmetrization construction uses the jucys Murphy last eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1118-L1123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1118-L1123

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_last_eq (n : ℕ) (z : Tens R P S.W (n + 1)) :
    xJM k S.EW (Fin.last n) z = Om k S.EW (Fin.last n) z +
      ∑ t : Fin n, permY k (Equiv.swap t.castSucc (Fin.last n)) z := by sorry
