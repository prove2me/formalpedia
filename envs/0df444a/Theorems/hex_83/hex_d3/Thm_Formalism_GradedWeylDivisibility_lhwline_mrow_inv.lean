-- Prove2me | Theorems.hex_83.hex_d3.Thm_Formalism_GradedWeylDivisibility_lhwline_mrow_inv
-- name    : Formalism.GradedWeylDivisibility.lhwline_mrow_inv
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:29:37.402443+00:00
-- url     : https://prove2.me/theorems/83d31cb8-0feb-419d-bc91-5388c37a61dc
-- title:
--   Graded Weyl Divisibility: lhwline mrow inv
-- statement:
--   The Graded Weyl Divisibility construction uses the lhwline mrow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LHwlineLemmas.lean#L112-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LHwlineLemmas.lean#L112-L128

import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_f0.hex_71.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwlineLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
variable {K : Type*} [Field K] {r n : ℕ}

theorem Formalism.GradedWeylDivisibility.lhwline_mrow_inv (φ : (Fin r × Fin n → K) → K) (hφ : lhwline_RInv φ) (p : Fin r)
    (t : Fin r → K) (x : Fin r × Fin n → K) (S : Finset (Fin r)) (hS : ∀ b ∈ S, p < b) :
    φ (lhwline_mrow p S t x) = φ x := by sorry
