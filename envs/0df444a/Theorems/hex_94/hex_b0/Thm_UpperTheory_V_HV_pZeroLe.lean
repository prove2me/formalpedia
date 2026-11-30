-- Prove2me | Theorems.hex_94.hex_b0.Thm_UpperTheory_V_HV_pZeroLe
-- name    : UpperTheory.V.HV.pZeroLe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:27:03.121129+00:00
-- url     : https://prove2.me/theorems/94b09a4b-2f27-52ed-b4bc-ad0e8bed1356
-- title:
--   HV: p Zero Le
-- statement:
--   The HV construction uses the p Zero Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PZeroLe.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PZeroLe.lean#L6-L14

import Mathlib.NumberTheory.Bertrand
import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_6e.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PZeroLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.pZeroLe :
    ∀ m : ℕ, 0 < m → (pZero m).Prime ∧ 5 ≤ pZero m ∧ ¬ pZero m ∣ m ∧ pZero m ≤ 2 * m + 10 := by sorry
