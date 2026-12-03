-- Prove2me | Theorems.hex_d5.hex_b5.Thm_UpperTheory_projBundleData_cech_existsUnique_simplex_of_vertices
-- name    : UpperTheory.projBundleData_cech_existsUnique_simplex_of_vertices
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:27.81423+00:00
-- url     : https://prove2.me/theorems/d5b54559-0ead-578d-9538-fb8806493645
-- title:
--   Upper Theory: proj Bundle Data cech exists Unique simplex of vertices
-- statement:
--   The Upper Theory construction uses the proj Bundle Data cech exists Unique simplex of vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataCechExistsUniqueSimplexOfVertices.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataCechExistsUniqueSimplexOfVertices.lean#L17-L44

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_14.hex_74.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataCechExistsUniqueSimplexOfVertices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.projBundleData_cech_existsUnique_simplex_of_vertices :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) (n : ℕ) (U : Scheme.{0}) (t : Fin (n + 1) → Sx (cech P.e) 0 U),
        (∀ i j, ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) (t i) = ((P.bunF ≫ P.pS).app (op ⦋0⦌)).app (op U) (t j)) →
        ∃! z : Sx (cech P.e) n U, ∀ i, Sx.along z (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) = t i := by sorry
