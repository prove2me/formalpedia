-- Prove2me | Theorems.hex_cb.hex_66.Thm_UpperTheory_projBundleData_exists_simplex_of_rel
-- name    : UpperTheory.projBundleData_exists_simplex_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:44:48.515423+00:00
-- url     : https://prove2.me/theorems/cb66da2e-3923-5f63-a0eb-58b33b04f46c
-- title:
--   Upper Theory: proj Bundle Data exists simplex of rel
-- statement:
--   The Upper Theory construction uses the proj Bundle Data exists simplex of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataExistsSimplexOfRel.lean#L7-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataExistsSimplexOfRel.lean#L7-L53

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsUniqueSimplexPullbackOfMapEq
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsSimplexOfRel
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

theorem UpperTheory.projBundleData_exists_simplex_of_rel :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) (n : ℕ) (U : Scheme.{0}) (t : Fin (n + 1) → P.PA.obj (op U)),
        (∀ i j, P.rel U (t i) (t j)) → ∃ z : Sx P.S n U, ∀ i, P.sv z i = t i := by sorry
