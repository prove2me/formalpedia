-- Prove2me | Theorems.hex_ac.hex_2d.Thm_UpperTheory_lerayHirsch_of_iso_square
-- name    : UpperTheory.lerayHirsch_of_iso_square
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:16:28.384197+00:00
-- url     : https://prove2.me/theorems/ac2d2fdc-c804-51cb-bb80-9c6be756e0ea
-- title:
--   Upper Theory: leray Hirsch of iso square
-- statement:
--   The Upper Theory construction uses the leray Hirsch of iso square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LerayHirschOfIsoSquare.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LerayHirschOfIsoSquare.lean#L26-L52

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
import Definitions.hex_47.hex_b9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsPullbackOfUniqueSimplicesPullback
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_d6.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfIsoSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.lerayHirsch_of_iso_square :
    ∀ (q : ℕ) [NeZero q] {X X' E E' : Spc} (π : X ⟶ E) (π' : X' ⟶ E') (u : X' ⟶ X) (b : E' ⟶ E) [IsIso u] [IsIso b], u ≫ π = π' ≫ b →
        ∀ {m : ℕ} (d e : Fin m → ℤ) (c : ∀ j, Ht q X (d j) (e j)), LH q π d e c → LH q π' d e (fun j => pull _ u _ _ (c j)) := by sorry
