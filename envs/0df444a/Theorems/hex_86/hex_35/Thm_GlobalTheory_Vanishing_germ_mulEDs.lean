-- Prove2me | Theorems.hex_86.hex_35.Thm_GlobalTheory_Vanishing_germ_mulEDs
-- name    : GlobalTheory.Vanishing.germ_mulEDs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:27.096844+00:00
-- url     : https://prove2.me/theorems/8635571b-f334-5a6c-82d8-4968e160ddd7
-- title:
--   Vanishing: germ mul EDs
-- statement:
--   The Vanishing construction uses the germ mul EDs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L592-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L592-L610

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L A B : LB Y}
  (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (s : Fin D → L.Sec)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
variable {n l : ℤ} {O : Y.Opens}
variable (e : (LB.div A (tw B L D)).Sec)
variable (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))

theorem GlobalTheory.Vanishing.germ_mulEDs (g : sectionsOnClosedSubscheme p (tw B L n) (cutIdeal hL s)) (z : (cutIdeal hL s).subscheme)
    (i : K.bundle.ι) (a : A.ι) (b : B.ι) (j : L.ι)
    (hi : (cutIdeal hL s).subschemeι z ∈ K.bundle.U i) (ha : (cutIdeal hL s).subschemeι z ∈ A.U a)
    (hb : (cutIdeal hL s).subschemeι z ∈ B.U b) (hj : (cutIdeal hL s).subschemeι z ∈ L.U j) :
    germ (fun _ => twIdx (M := tens K.bundle A) n (i, a) j) z (Opens.mem_top z)
        (mem_pull.2 ((mem_tw_U (M := tens K.bundle A)).2 ⟨⟨hi, ha⟩, hj⟩))
        (mulEDs K hL hA hB s hS n e he g) =
      ((cutIdeal hL s).subschemeι.stalkMap z).hom
          (ger _ (memInf ha (mem_tw_U.2 ⟨hb, hj⟩)) (e.f (a, twIdx D b j)) *
            ger _ (memInf hi hj) (K.jacFun s i j)) *
        germ (fun _ => twIdx n b j) z (Opens.mem_top z) (mem_pull.2 (mem_tw_U.2 ⟨hb, hj⟩)) g := by sorry
