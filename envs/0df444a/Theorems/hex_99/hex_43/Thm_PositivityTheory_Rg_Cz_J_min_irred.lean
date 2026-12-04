-- Prove2me | Theorems.hex_99.hex_43.Thm_PositivityTheory_Rg_Cz_J_min_irred
-- name    : PositivityTheory.Rg.Cz.J.min_irred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:18:47.609835+00:00
-- url     : https://prove2.me/theorems/99433509-c9db-5c18-bc4a-5ef812103b63
-- title:
--   J: min irred
-- statement:
--   The J construction uses the min irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L58-L77

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
variable {T}

theorem PositivityTheory.Rg.Cz.J.min_irred (hadj : ∀ g, ∃ g', T g' = (T g)ᴴ) {D : Submodule ℂ (I → ℂ)} {v₀ : I → ℂ}
    {S : Submodule ℂ (EuclideanSpace ℂ I)} (hS : Good T D v₀ S)
    (hmin : ∀ S', Good T D v₀ S' → Module.finrank ℂ S ≤ Module.finrank ℂ S')
    {A : Submodule ℂ (EuclideanSpace ℂ I)} (hA : Stab T A) (hAS : A ≤ S) : A = ⊥ ∨ A = S := by sorry
