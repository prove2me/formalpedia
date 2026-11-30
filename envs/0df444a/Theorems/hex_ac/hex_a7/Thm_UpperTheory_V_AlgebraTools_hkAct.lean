-- Prove2me | Theorems.hex_ac.hex_a7.Thm_UpperTheory_V_AlgebraTools_hkAct
-- name    : UpperTheory.V.AlgebraTools.hkAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:30.272226+00:00
-- url     : https://prove2.me/theorems/aca7a8d6-9076-520b-baab-7f19f1ea6d56
-- title:
--   Algebra Tools: hk Act
-- statement:
--   The Algebra Tools construction uses the hk Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SwapOne.lean#L61-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SwapOne.lean#L61-L112

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_5a.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkBern
import Definitions.hex_8f.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SwapOneAlt
import Definitions.hex_6a.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqOneOfStrictMono
import Definitions.hex_d3.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkInd
import Definitions.hex_01.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SwapOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkAct :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (q : R) (H : Type) [Ring H] [Algebra R H] (b : Bern n q H) (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) R) K] [IsFractionRing (MvPolynomial (Fin n) R) K] (w : Perm (Fin n)),
      ∃ f : Perm (Fin n) → K,
        (∀ x : MvPolynomial (Fin n) R, ∃ y : MvPolynomial (Fin n) R, b.T w * b.th x * b.one = b.th y * b.one ∧
          algebraMap _ K y = ∑ u, f u * algebraMap _ K (rename u x)) ∧
        f w = ∏ p ∈ invSet w, algebraMap (MvPolynomial (Fin n) R) K (X p.1 - C q * X p.2) / algebraMap (MvPolynomial (Fin n) R) K (X p.1 - X p.2) ∧
        ∀ u, u ≠ w → invN w ≤ invN u → f u = 0 := by sorry
