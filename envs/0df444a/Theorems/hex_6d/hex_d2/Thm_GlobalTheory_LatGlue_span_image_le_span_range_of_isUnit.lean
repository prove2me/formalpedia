-- Prove2me | Theorems.hex_6d.hex_d2.Thm_GlobalTheory_LatGlue_span_image_le_span_range_of_isUnit
-- name    : GlobalTheory.LatGlue.span_image_le_span_range_of_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:32:08.372346+00:00
-- url     : https://prove2.me/theorems/6dd2adaf-611b-55d4-9ae0-97f17c0c8e03
-- title:
--   Lat Glue: span image le span range of is Unit
-- statement:
--   The Lat Glue construction uses the span image le span range of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentSubmodulesGlueFinite.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentSubmodulesGlueFinite.lean#L18-L32

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
import Definitions.hex_81.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasisStatement
import Definitions.hex_ed.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmodulesGlueFinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory.QCoh GlobalTheory.PerfdLat GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.LB (resG_resG)
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.span_image_le_span_range_of_isUnit {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {h : ℕ}
    (P : Submodule R (Fin h → R)) (g : R) (hg : IsUnit (σ g)) (b : Fin h → Fin h → R)
    (hb : ∀ u ∈ P, ∃ n : ℕ, g ^ n • u ∈ Submodule.span R (Set.range b)) :
    Submodule.span S (piMap σ (Fin h) '' (P : Set (Fin h → R))) ≤
      Submodule.span S (Set.range fun l => piMap σ (Fin h) (b l)) := by sorry
