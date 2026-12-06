-- Prove2me | Theorems.hex_90.hex_be.Thm_UpperTheory_Gal_Seam_Spec_nat_entry
-- name    : UpperTheory.Gal.Seam.Spec.nat_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:11:57.759696+00:00
-- url     : https://prove2.me/theorems/90beff98-3726-5442-80cc-02d1c760ff84
-- title:
--   Spec: nat entry
-- statement:
--   The Spec construction uses the nat entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L282-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L282-L307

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

theorem UpperTheory.Gal.Seam.Spec.nat_entry (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) (he : IsoNat e) {M M' : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm)
    (hM' : M'.Sm) {n : ℕ} (F : Frame (K := K) M.q n) (F' : Frame (K := K) M'.q n) (u : M'.X ⟶ M.X)
    (hu : u ≫ M.p = M'.p) :
    Hm P e hM' F' * F.etMat F' (CrystallineSemistableComparison.Model.genMap_q u hu) =
      F.hodgeMat F' (CrystallineSemistableComparison.Model.genMap_q u hu) * Hm P e hM F := by sorry
