-- Prove2me | Theorems.hex_c0.hex_76.Thm_Formalism_MainNotions_LemmaBAlt_canonical_Psi_linear_independent
-- name    : Formalism.MainNotions.LemmaBAlt.canonical_Psi_linear_independent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:26.44335+00:00
-- url     : https://prove2.me/theorems/c076c198-76ac-5691-b25b-25d5d5b2935d
-- title:
--   Lemma BAlt: canonical Psi linear independent
-- statement:
--   The Lemma BAlt construction uses the canonical Psi linear independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L389-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L389-L404

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.canonical_Psi_linear_independent (D : Formalism.BasicNotions.D7) (h17 : PathBasisOverRing D) (F : Type) [Field F] {N n : ℕ}
    (LL : Letters (Fin N)) (B : Fin N → ℕ) (mu : Fin n → ℤ) :
    LinearIndependent F (fun P : {P : PPath n N LL B // pEnd P.mu = mu} => Psi F P.1.mu (Ican P.1.mu)) := by sorry
