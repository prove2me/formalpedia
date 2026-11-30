-- Prove2me | Theorems.hex_68.hex_61.Thm_UpperTheory_V_AlgebraTools_hkDualEx
-- name    : UpperTheory.V.AlgebraTools.hkDualEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:25.264165+00:00
-- url     : https://prove2.me/theorems/6861f317-0752-4e1b-8f1b-a6b39551fee5
-- title:
--   Algebra Tools: hk Dual Ex
-- statement:
--   The Algebra Tools construction uses the hk Dual Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDualEx.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDualEx.lean#L14-L41

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_3e.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDualEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkDualEx :
    ∀ (R : Type) [CommRing R] (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (a b : ι → MvPolynomial (Fin n) R), IsDual a b := by sorry
