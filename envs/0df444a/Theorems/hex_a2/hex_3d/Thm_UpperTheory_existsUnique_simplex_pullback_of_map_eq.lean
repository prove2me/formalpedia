-- Prove2me | Theorems.hex_a2.hex_3d.Thm_UpperTheory_existsUnique_simplex_pullback_of_map_eq
-- name    : UpperTheory.existsUnique_simplex_pullback_of_map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:46:18.959458+00:00
-- url     : https://prove2.me/theorems/a23d503d-177b-5484-a3d7-adbc0652763b
-- title:
--   Upper Theory: exists Unique simplex pullback of map eq
-- statement:
--   The Upper Theory construction uses the exists Unique simplex pullback of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsUniqueSimplexPullbackOfMapEq.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsUniqueSimplexPullbackOfMapEq.lean#L5-L17

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsUniqueSimplexPullbackOfMapEq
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

theorem UpperTheory.existsUnique_simplex_pullback_of_map_eq :
    ∀ {X Y Z : Spc} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ) (U : Scheme.{0}) (s : Sx X n U) (t : Sx Y n U),
        Sx.map f s = Sx.map g t →
        ∃! z : Sx (pullback f g) n U, Sx.map (pullback.fst f g) z = s ∧ Sx.map (pullback.snd f g) z = t := by sorry
