-- Prove2me | Theorems.hex_76.hex_25.Thm_UpperTheory_Gal_Seam_Spec_exists_inv_of_inj
-- name    : UpperTheory.Gal.Seam.Spec.exists_inv_of_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:11:39.556861+00:00
-- url     : https://prove2.me/theorems/7625dd1e-6df7-5835-bd0c-6742849d8ef8
-- title:
--   Spec: exists inv of inj
-- statement:
--   The Spec construction uses the exists inv of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L48-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L48-L66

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

theorem UpperTheory.Gal.Seam.Spec.exists_inv_of_inj (H : Matrix m (Fin d) R) (hc : Fintype.card m = d) (hi : ∀ z, H.mulVec z = 0 → z = 0) :
    ∃ Ψ : Matrix (Fin d) m R, Ψ * H = 1 ∧ H * Ψ = 1 := by sorry
