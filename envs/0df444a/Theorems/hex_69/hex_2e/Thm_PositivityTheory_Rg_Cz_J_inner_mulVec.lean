-- Prove2me | Theorems.hex_69.hex_2e.Thm_PositivityTheory_Rg_Cz_J_inner_mulVec
-- name    : PositivityTheory.Rg.Cz.J.inner_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:17:07.335863+00:00
-- url     : https://prove2.me/theorems/692e899a-56ab-53b1-bc20-777e00fd704d
-- title:
--   J: inner mul Vec
-- statement:
--   The J construction uses the inner mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L20-L23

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

theorem PositivityTheory.Rg.Cz.J.inner_mulVec (M : Matrix I I ℂ) (s x : EuclideanSpace ℂ I) :
    ⟪s, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℂ = ⟪WithLp.toLp 2 (Mᴴ *ᵥ s.ofLp), x⟫_ℂ := by sorry
