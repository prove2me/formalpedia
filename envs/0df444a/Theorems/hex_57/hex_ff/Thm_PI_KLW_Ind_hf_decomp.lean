-- Prove2me | Theorems.hex_57.hex_ff.Thm_PI_KLW_Ind_hf_decomp
-- name    : PI.KLW.Ind.hf_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:33:01.442006+00:00
-- url     : https://prove2.me/theorems/57fff263-71ca-4ff4-a763-641ce0b6053b
-- title:
--   Ind: hf decomp
-- statement:
--   The Ind construction uses the hf decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalLatticeIsomorphism/LatticeFromNormOneInduction.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalLatticeIsomorphism/LatticeFromNormOneInduction.lean#L104-L111

import Mathlib
import Definitions.hex_b9.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_IndBasic
import Definitions.hex_ec.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_LatticeFromNormOneInduction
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
open NumberField
open PI PI.KLW PI.KLW.Ind
open PI.KLW

theorem PI.KLW.Ind.hf_decomp {K : Type} [Field K] (c : K →+* K) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (a b : {i // i ≠ i0} → K) (x y : K) :
    hf c (extL i0 a + x • Pi.single i0 1) (extL i0 b + y • Pi.single i0 1)
      = hf c a b + x * c y := by sorry
