-- Prove2me | Theorems.hex_a2.hex_82.Thm_GlobalTheory_T_low_term_le_second_real_place_bounds
-- name    : GlobalTheory.T.low_term_le_second_real_place_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:40:50.066404+00:00
-- url     : https://prove2.me/theorems/a28243a5-4e8c-5eba-bcb8-f9b804b2d2f9
-- title:
--   T: low term le second real place bounds
-- statement:
--   The T construction uses the low term le second real place bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LowTermLeSecondRealPlaceBoundsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LowTermLeSecondRealPlaceBoundsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowTermLeSecondRealPlaceBounds
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_d5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowTermLeSecondRealPlaceBoundsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.low_term_le_second_real_place_bounds : ∀ (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (ce : ErrC) (Xe : ErrX D) (dG : ℕ → ℕ), L.FDef → dG 0 = 0 → (∀ j, dG j ≤ padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam) → WeilJacquetShalikaLaw.lowS L Xe K ce 1 u w ≤ (∑ j ∈ Finset.Icc 1 D.R.m, ∑ t ∈ reps X (D.what₂.places.resChar w), if ((D.what₂.places.resChar w) : ℝ) ≤ L.sc.X'' D.R.n then FOrb D j (D.what₂.places.resChar w) (true, t) - OrbitPlaces.errF L K ce j (D.what₂.places.resChar w) (true, t) else 0) - ∑ j ∈ Finset.range D.R.m, (dG j : ℝ) := by sorry
