-- Prove2me | Theorems.hex_71.hex_9c.Thm_LateralTheory_E_E4_X_not_mem_ker_killFirst
-- name    : LateralTheory.E.E4.X_not_mem_ker_killFirst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:35.343614+00:00
-- url     : https://prove2.me/theorems/719cb427-8a17-5c06-864b-470049ceab49
-- title:
--   E4: X not mem ker kill First
-- statement:
--   The E4 construction uses the X not mem ker kill First property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfD.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfD.lean#L19-L21

import Definitions.hex_b6.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfC
import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open MvPolynomial

theorem LateralTheory.E.E4.X_not_mem_ker_killFirst (k : Type) [Field k] (s j : ℕ) (i : Fin s) (hi : ¬ i.val < j) :
    (X i : MvPolynomial (Fin s) k) ∉ RingHom.ker (killFirst k s j) := by sorry
