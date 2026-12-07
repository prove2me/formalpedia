-- Prove2me | Theorems.hex_b3.hex_5c.Thm_UpperTheory_finite_selmerModule_of_finite_cohomology
-- name    : UpperTheory.finite_selmerModule_of_finite_cohomology
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:20.234918+00:00
-- url     : https://prove2.me/theorems/b35cbbb8-4cec-5ad9-bc19-ed34bbc8d84f
-- title:
--   Upper Theory: finite selmer Module of finite cohomology
-- statement:
--   The Upper Theory construction uses the finite selmer Module of finite cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/FiniteSelmerModuleOfFiniteCohomology.lean#L35-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/FiniteSelmerModuleOfFiniteCohomology.lean#L35-L85

import Definitions.hex_12.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ContOfKer
import Definitions.hex_8f.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdKill
import Definitions.hex_42.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_PolZCases
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Definitions.hex_95.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteSelmerModuleOfFiniteCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.finite_selmerModule_of_finite_cohomology :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (e : ℕ), FinH l G.Γ → (SelM h x (x.Am e)).Finite := by sorry
