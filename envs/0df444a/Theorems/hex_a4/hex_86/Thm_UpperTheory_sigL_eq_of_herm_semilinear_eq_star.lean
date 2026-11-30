-- Prove2me | Theorems.hex_a4.hex_86.Thm_UpperTheory_sigL_eq_of_herm_semilinear_eq_star
-- name    : UpperTheory.sigL_eq_of_herm_semilinear_eq_star
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:42.93116+00:00
-- url     : https://prove2.me/theorems/a4863978-a42c-534e-90b5-e67bb3d4f7ac
-- title:
--   Upper Theory: sig L eq of herm semilinear eq star
-- statement:
--   The Upper Theory construction uses the sig L eq of herm semilinear eq star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SigLEqOfHermSemilinearEqStar.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SigLEqOfHermSemilinearEqStar.lean#L40-L52

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_36.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SigLEqOfHermSemilinearEqStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob Matrix

theorem UpperTheory.sigL_eq_of_herm_semilinear_eq_star :
    ∀ (K : Type) [Field K] [CharZero K] (Δ τ c : K) (d m : EL Δ τ), τ ^ 2 - 4 ≠ 0 →
        (∀ x y : Sp Δ τ, herm c m (semi d x) (semi d y) = star (herm c m x y)) → sigL m = m * d * star (sigL d) := by sorry
