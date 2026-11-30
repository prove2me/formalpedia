-- Prove2me | Theorems.hex_4c.hex_ab.Thm_Formalism_GradedWeylDivisibility_initMinor_mem
-- name    : Formalism.GradedWeylDivisibility.initMinor_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:09:37.027134+00:00
-- url     : https://prove2.me/theorems/4cabe617-b938-43f1-a24d-eb2791b36a2e
-- title:
--   Graded Weyl Divisibility: init Minor mem
-- statement:
--   The Graded Weyl Divisibility construction uses the init Minor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LBidetMinor.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LBidetMinor.lean#L100-L110

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_86.hex_06.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetMinor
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

theorem Formalism.GradedWeylDivisibility.initMinor_mem {R : Type*} [CommRing R] {r n s : ℕ}
    (I : Fin s → Fin r) (hs : s ≤ n) :
    initMinor R I hs ∈ dualWeyl R r n (initW n s) := by sorry
