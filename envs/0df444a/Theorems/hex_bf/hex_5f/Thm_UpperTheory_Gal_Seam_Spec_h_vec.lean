-- Prove2me | Theorems.hex_bf.hex_5f.Thm_UpperTheory_Gal_Seam_Spec_h_vec
-- name    : UpperTheory.Gal.Seam.Spec.h_vec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:56.705716+00:00
-- url     : https://prove2.me/theorems/bf5f9d98-702b-504b-aa2d-b846a1b27a34
-- title:
--   Spec: h vec
-- statement:
--   The Spec construction uses the h vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L173-L177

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
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}

theorem UpperTheory.Gal.Seam.Spec.h_vec (P : CrystallineSemistableComparison.HT.HTPre l K.1) (M : CrystallineSemistableComparison.Model l K.1) (a n : ℕ) {ι : Type} (s : Finset ι) (r : ι → ℚ_[l])
    (v : ι → M.V n) (φ : Module.Dual K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n)) :
    P.h M a n (∑ i ∈ s, r i • v i) φ = ∑ i ∈ s, CrystallineSemistableComparison.HT.qC l (r i) * P.h M a n (v i) φ := by sorry
