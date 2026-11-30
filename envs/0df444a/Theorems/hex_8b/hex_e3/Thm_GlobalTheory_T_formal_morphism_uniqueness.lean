-- Prove2me | Theorems.hex_8b.hex_e3.Thm_GlobalTheory_T_formal_morphism_uniqueness
-- name    : GlobalTheory.T.formal_morphism_uniqueness
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:23.004498+00:00
-- url     : https://prove2.me/theorems/8be3759b-e77b-46db-a4fe-80c5e0b579e8
-- title:
--   T: formal morphism uniqueness
-- statement:
--   The T construction uses the formal morphism uniqueness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismUniquenessStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismUniquenessStatement.lean#L7-L12

import Mathlib
import Definitions.hex_0e.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismUniqueness
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismUniquenessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formal_morphism_uniqueness : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R →
  ∀ (X Z : Over (Spec (CommRingCat.of R))), IsProper X.hom → IsSeparated Z.hom →
  ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (b : ∀ e, (Y e).left ⟶ X.left),
    (∀ e, IsPullback (b e) (Y e).hom X.hom (thick R I e)) →
  ∀ g g' : X ⟶ Z, (∀ e, b e ≫ g.left = b e ≫ g'.left) → g = g' := by sorry
