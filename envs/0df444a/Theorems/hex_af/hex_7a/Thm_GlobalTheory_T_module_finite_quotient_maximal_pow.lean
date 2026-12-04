-- Prove2me | Theorems.hex_af.hex_7a.Thm_GlobalTheory_T_module_finite_quotient_maximal_pow
-- name    : GlobalTheory.T.module_finite_quotient_maximal_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:44:39.988978+00:00
-- url     : https://prove2.me/theorems/af7a4d19-75a2-540a-a3f5-fa96f672176d
-- title:
--   T: module finite quotient maximal pow
-- statement:
--   The T construction uses the module finite quotient maximal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ModuleFiniteQuotientMaximalPowStatement.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ModuleFiniteQuotientMaximalPowStatement.lean#L6-L24

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_20.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ModuleFiniteQuotientMaximalPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.module_finite_quotient_maximal_pow : ∀ {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A] (m : Ideal A), Module.Finite K (A ⧸ m) → ∀ k : ℕ, Module.Finite K (A ⧸ m ^ k) := by sorry
