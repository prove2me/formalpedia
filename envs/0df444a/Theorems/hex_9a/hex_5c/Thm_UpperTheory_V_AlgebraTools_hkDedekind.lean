-- Prove2me | Theorems.hex_9a.hex_5c.Thm_UpperTheory_V_AlgebraTools_hkDedekind
-- name    : UpperTheory.V.AlgebraTools.hkDedekind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:59:41.878002+00:00
-- url     : https://prove2.me/theorems/9a5c1730-be76-4404-a136-d4b38050a95f
-- title:
--   Algebra Tools: hk Dedekind
-- statement:
--   The Algebra Tools construction uses the hk Dedekind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDedekind.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDedekind.lean#L5-L24

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_80.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkDedekind :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) R) K] [IsFractionRing (MvPolynomial (Fin n) R) K] (f : Perm (Fin n) → K),
      (∀ x : MvPolynomial (Fin n) R, ∑ u, f u * algebraMap _ K (rename u x) = 0) → f = 0 := by sorry
