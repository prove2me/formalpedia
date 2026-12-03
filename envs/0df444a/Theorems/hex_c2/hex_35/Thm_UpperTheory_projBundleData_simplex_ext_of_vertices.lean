-- Prove2me | Theorems.hex_c2.hex_35.Thm_UpperTheory_projBundleData_simplex_ext_of_vertices
-- name    : UpperTheory.projBundleData_simplex_ext_of_vertices
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:48.633177+00:00
-- url     : https://prove2.me/theorems/c235be28-f82a-5aea-bf70-e3ab0c2015c0
-- title:
--   Upper Theory: proj Bundle Data simplex ext of vertices
-- statement:
--   The Upper Theory construction uses the proj Bundle Data simplex ext of vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataSimplexExtOfVertices.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataSimplexExtOfVertices.lean#L20-L39

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsUniqueSimplexPullbackOfMapEq
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataSimplexExtOfVertices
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

theorem UpperTheory.projBundleData_simplex_ext_of_vertices :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) {n : ℕ} {U : Scheme.{0}} (z z' : Sx P.S n U),
        (∀ i, P.sv z i = P.sv z' i) → z = z' := by sorry
