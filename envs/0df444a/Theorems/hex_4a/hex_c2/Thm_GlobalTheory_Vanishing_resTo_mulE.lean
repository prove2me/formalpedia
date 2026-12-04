-- Prove2me | Theorems.hex_4a.hex_c2.Thm_GlobalTheory_Vanishing_resTo_mulE
-- name    : GlobalTheory.Vanishing.resTo_mulE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:05:30.289781+00:00
-- url     : https://prove2.me/theorems/4ac2995e-caf8-586c-9548-73a9512ef9fd
-- title:
--   Vanishing: res To mul E
-- statement:
--   The Vanishing construction uses the res To mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L580-L584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L580-L584

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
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
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L A B : LB Y}
  (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (s : Fin D → L.Sec)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
variable {n l : ℤ} {O : Y.Opens}
variable (e : (LB.div A (tw B L D)).Sec)
variable (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))

theorem GlobalTheory.Vanishing.resTo_mulE (hO : SuppIn O (cutIdeal hL s)) (h : n + D = l)
    (f : H0 p (tw (tens K.bundle B) L l) O) :
    resTo hO (mulE K hL hA hB e h f) = mulEOn K hL hA hB s e he h (resTo hO f) := by sorry
