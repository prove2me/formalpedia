-- Prove2me | Theorems.hex_ca.hex_78.Thm_UpperTheory_subsingleton_cohomologyClass_chains_of_acy_locally_exact
-- name    : UpperTheory.subsingleton_cohomologyClass_chains_of_acy_locally_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:21:13.712787+00:00
-- url     : https://prove2.me/theorems/ca7883c8-71fd-59e9-9bca-7e653e37f1f3
-- title:
--   Upper Theory: subsingleton cohomology Class chains of acy locally exact
-- statement:
--   The Upper Theory construction uses the subsingleton cohomology Class chains of acy locally exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonCohomologyClassChainsOfAcyLocallyExa.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonCohomologyClassChainsOfAcyLocallyExa.lean#L8-L34

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_61.hex_91.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonCohomologyClassOfBoundedOfCyclesLift
import Definitions.hex_3f.hex_ff.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPrimitiveFreeOfAcyLocallyExact
import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonCohomologyClassChainsOfAcyLocallyExa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.subsingleton_cohomologyClass_chains_of_acy_locally_exact :
    ∀ (C : Cx ℤ) (a : ℤ) [C.IsStrictlyGE a] (E : Spc), (∀ s, Acy (fun U => Nonempty (Sx E 0 U)) (C.X s)) → (∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → ∀ (n : ℤ) (b : Sec (C.X n) U), Sec.map (C.d n (n + 1)) b = 0 → Loc U fun V g => ∃ c : Sec (C.X (n - 1)) V, Sec.map (C.d (n - 1) n) c = Sec.res g b) → ∀ n : ℤ, Subsingleton (CohomologyClass ((chains ℤ).obj E) C n) := by sorry
