-- Prove2me | Theorems.hex_5f.hex_a6.Thm_PI_FockOneDegW_Diag_fockAct1_monomial
-- name    : PI.FockOneDegW.Diag.fockAct1_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:31:55.774721+00:00
-- url     : https://prove2.me/theorems/5fa6917d-a5f8-54a7-9568-8987db0ac1b2
-- title:
--   Diag: fock Act1 monomial
-- statement:
--   The Diag construction uses the fock Act1 monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/OmEDiagMonomial.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockDegreeOne/OmEDiagMonomial.lean#L90-L94

import Definitions.hex_ce.hex_0d.Def_Formalism_PeriodIntegrals_FockDegreeTwoParts
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action
open PI PI.FockOneDegW PI.FockOneDegW.Diag

theorem PI.FockOneDegW.Diag.fockAct1_monomial (p q r s : ℕ) (a : Ix p q) (β : Ln p q r s →₀ ℕ) :
    fockAct1 p q r s (Eab a a) (MvPolynomial.monomial β (1 : ℂ)) =
      ((W1 a β : ℚ) : ℂ) • MvPolynomial.monomial β (1 : ℂ) := by sorry
