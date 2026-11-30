-- Prove2me | Theorems.hex_b1.hex_b0.Thm_PI_EntAtD_W_Br_symm_add_single
-- name    : PI.EntAtD.W.Br.symm_add_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:23.553261+00:00
-- url     : https://prove2.me/theorems/b1b0c998-caf9-59f5-84bb-8cf6fae51abe
-- title:
--   Br: symm add single
-- statement:
--   The Br construction uses the symm add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L63-L70

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}

theorem PI.EntAtD.W.Br.symm_add_single (m : XV H N0 →₀ ℕ) (κ : ZV H N0 N1 →₀ ℕ) (v : ZV H N0 N1) :
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ) : XZ (Bool × H) N0 N1 →₀ ℕ) +
        Finsupp.single (Sum.inr v) 1 =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ + Finsupp.single v 1) := by sorry
