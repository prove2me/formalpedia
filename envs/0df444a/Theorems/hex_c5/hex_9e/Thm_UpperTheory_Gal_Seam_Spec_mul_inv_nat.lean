-- Prove2me | Theorems.hex_c5.hex_9e.Thm_UpperTheory_Gal_Seam_Spec_mul_inv_nat
-- name    : UpperTheory.Gal.Seam.Spec.mul_inv_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:13:23.128026+00:00
-- url     : https://prove2.me/theorems/c59ec0d4-a1b5-5bb6-8ceb-65fc24510f26
-- title:
--   Spec: mul inv nat
-- statement:
--   The Spec construction uses the mul inv nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L86-L91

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

theorem UpperTheory.Gal.Seam.Spec.mul_inv_nat {n m' n' : Type} [Fintype n] [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n']
    [DecidableEq n'] (H : Matrix m n R) (Φ : Matrix n m R) (H' : Matrix m' n' R) (Φ' : Matrix n' m' R) (E : Matrix n' n R)
    (G : Matrix m' m R) (h1 : Φ' * H' = 1) (h2 : H * Φ = 1) (h : H' * E = G * H) : E * Φ = Φ' * G := by sorry
