-- Prove2me | Theorems.hex_8c.hex_d8.Thm_UpperTheory_Gal_Seam_Spec_coord_pull
-- name    : UpperTheory.Gal.Seam.Spec.coord_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:14.602639+00:00
-- url     : https://prove2.me/theorems/8cd8bf4b-0589-5ebc-a7eb-5aee0a347e10
-- title:
--   Spec: coord pull
-- statement:
--   The Spec construction uses the coord pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L256-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L256-L280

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

theorem UpperTheory.Gal.Seam.Spec.coord_pull (e : IsoFam K) (he : IsoNat e) {M M' : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) (hM' : M'.Sm) {n : ℕ}
    (F : Frame (K := K) M.q n) (F' : Frame (K := K) M'.q n) (u : M'.X ⟶ M.X) (hu : u ≫ M.p = M'.p) (a : Fin (n + 1))
    (j' : Fin (F'.e a)) :
    (hb e hM' F' a).coord j' ∘ₗ CrystallineSemistableComparison.HT.pullH (CrystallineSemistableComparison.Model.genMap u hu) (CrystallineSemistableComparison.Model.genMap_q u hu) a n =
      ∑ j, LinearMap.toMatrix (F.c a) (F'.c a) (GlobalTheory.HodgeCoh.hodgePull (CrystallineSemistableComparison.Model.genMap_q u hu) a (n - a)) j' j •
        (hb e hM F a).coord j := by sorry
