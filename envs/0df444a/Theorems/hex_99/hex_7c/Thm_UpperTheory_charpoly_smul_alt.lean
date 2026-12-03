-- Prove2me | Theorems.hex_99.hex_7c.Thm_UpperTheory_charpoly_smul_alt
-- name    : UpperTheory.charpoly_smul_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:17.734138+00:00
-- url     : https://prove2.me/theorems/997c51e1-4e78-5d1b-a8c6-c739c3a570fd
-- title:
--   Upper Theory: charpoly smul alt
-- statement:
--   The Upper Theory construction uses the charpoly smul alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/CharpolySmulSeparable.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/CharpolySmulSeparable.lean#L8-L12

import Mathlib
import Definitions.hex_fd.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolySmul
import Definitions.hex_14.hex_42.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_CharpolySmulSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory

theorem UpperTheory.charpoly_smul_alt {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k) {c : k} (hc : c ≠ 0) :
    (c • M).charpoly =
      C (c ^ Fintype.card ι) * M.charpoly.comp (C c⁻¹ * X) := by sorry
