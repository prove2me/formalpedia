-- Prove2me | Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_of_stable
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_of_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:55.720107+00:00
-- url     : https://prove2.me/theorems/7b2caddf-47d7-517e-ad30-e8c6851dc49f
-- title:
--   Pf: ycond of stable
-- statement:
--   The Pf construction uses the ycond of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L90-L93

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_of_stable (LL : ChainLetters N) (j : ℕ) (M : WithTop ℤ) (V : Submodule K (MvPolynomial (Fin N × Fin r) K))
    (h1 : V ≤ MvPolynomial.restrictSupport K {m | ((chWt LL j 0 m : ℤ) : WithTop ℤ) ≤ M}) (h2 : chStable K LL j V) :
    V ≤ YCond K (r := r) LL j M := by sorry
