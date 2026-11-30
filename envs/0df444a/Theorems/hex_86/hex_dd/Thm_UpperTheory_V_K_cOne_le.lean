-- Prove2me | Theorems.hex_86.hex_dd.Thm_UpperTheory_V_K_cOne_le
-- name    : UpperTheory.V.K.cOne_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:54:59.404873+00:00
-- url     : https://prove2.me/theorems/86dd8575-cd6e-587a-8477-d47a56583ec7
-- title:
--   K: c One le
-- statement:
--   The K construction uses the c One le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Bridge.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Bridge.lean#L28-L30

import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.cOne_le (m : ℕ) : cOne m ≤ m * (m + 3) := by sorry
