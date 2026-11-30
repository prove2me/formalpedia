-- Prove2me | Theorems.hex_b6.hex_05.Thm_UpperTheory_projectiveLine_std_opens_basicOpen_generators
-- name    : UpperTheory.projectiveLine_std_opens_basicOpen_generators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:14.24312+00:00
-- url     : https://prove2.me/theorems/b605b452-6e68-49e4-b1e0-aa70248ac599
-- title:
--   Upper Theory: projective Line std opens basic Open generators
-- statement:
--   The Upper Theory construction uses the projective Line std opens basic Open generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProjectiveLineStdOpensBasicOpenGenerators.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProjectiveLineStdOpensBasicOpenGenerators.lean#L74-L88

import Mathlib
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_6d.hex_5c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveLineStdOpensBasicOpenGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsMultivariableHensel
open GroundTheory.Arith.SchemeCoh ProjSpace UpperTheory.ProjectiveLineClosure
attribute [local instance] MvPolynomial.gradedAlgebra

theorem UpperTheory.projectiveLine_std_opens_basicOpen_generators :
    ∃ (τ : Γ(P1, stdOpen 0)) (σ : Γ(P1, stdOpen 1)),
        IsAffineOpen (stdOpen 0) ∧ IsAffineOpen (stdOpen 1) ∧
        Subring.closure {τ} = ⊤ ∧ Subring.closure {σ} = ⊤ ∧
        P1.basicOpen τ = stdOpen 0 ⊓ stdOpen 1 ∧ P1.basicOpen σ = stdOpen 0 ⊓ stdOpen 1 ∧
        P1.presheaf.map (homOfLE (inf_le_left : stdOpen 0 ⊓ stdOpen 1 ≤ stdOpen 0)).op τ *
          P1.presheaf.map (homOfLE (inf_le_right : stdOpen 0 ⊓ stdOpen 1 ≤ stdOpen 1)).op σ = 1 := by sorry
