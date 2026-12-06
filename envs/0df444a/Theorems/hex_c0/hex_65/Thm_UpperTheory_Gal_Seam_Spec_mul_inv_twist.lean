-- Prove2me | Theorems.hex_c0.hex_65.Thm_UpperTheory_Gal_Seam_Spec_mul_inv_twist
-- name    : UpperTheory.Gal.Seam.Spec.mul_inv_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:12:18.702691+00:00
-- url     : https://prove2.me/theorems/c065bbe0-a7d4-5129-99a4-1db1e96bb6d4
-- title:
--   Spec: mul inv twist
-- statement:
--   The Spec construction uses the mul inv twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L78-L84

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {R : Type} [Field R] {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}

theorem UpperTheory.Gal.Seam.Spec.mul_inv_twist {n : Type} [Fintype n] [DecidableEq n] (H : Matrix m n R) (Φ : Matrix n m R) (ρ : Matrix n n R)
    (D Dp : Matrix m m R) (Hσ : Matrix m n R) (Φσ : Matrix n m R) (h1 : Φ * H = 1) (h2 : D * Dp = 1)
    (h3 : Dp * (H * ρ) = Hσ) (h4 : Hσ * Φσ = 1) : ρ * Φσ = Φ * D := by sorry
