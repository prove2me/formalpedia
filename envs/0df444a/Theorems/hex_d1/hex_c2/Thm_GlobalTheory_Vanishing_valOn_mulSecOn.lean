-- Prove2me | Theorems.hex_d1.hex_c2.Thm_GlobalTheory_Vanishing_valOn_mulSecOn
-- name    : GlobalTheory.Vanishing.valOn_mulSecOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:05:19.283391+00:00
-- url     : https://prove2.me/theorems/d1c28e10-0714-5aa7-9f92-4837bfde5399
-- title:
--   Vanishing: val On mul Sec On
-- statement:
--   The Vanishing construction uses the val On mul Sec On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L215-L222

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId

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
variable {p : Y ⟶ Sp k} {L M : LB Y} (hM : M.IsLB) (hL : L.IsLB) {O : Y.Opens}
  {I : Y.IdealSheafData} {n l : ℤ} {a b : ℕ} {ι : Type}

theorem GlobalTheory.Vanishing.valOn_mulSecOn {R : Type} [CommRing R] (w : L.Sec) (h : n + 1 = l) (g : sectionsOnClosedSubscheme p (tw M L n) I)
    (x : Sp R ⟶ I.subscheme) (i : M.ι) (j : L.ι) (hj : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ L.U j)
    (h₁ : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ (tw M L n).U (twIdx n i j))
    (h₂ : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ (tw M L l).U (twIdx l i j)) :
    valOn x (twIdx l i j) h₂ (mulSecOn hM hL w h g) =
      evalPt (x ≫ I.subschemeι) _ hj (w.f j) * valOn x (twIdx n i j) h₁ g := by sorry
