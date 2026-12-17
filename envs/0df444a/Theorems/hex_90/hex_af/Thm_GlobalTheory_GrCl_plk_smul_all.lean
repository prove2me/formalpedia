-- Prove2me | Theorems.hex_90.hex_af.Thm_GlobalTheory_GrCl_plk_smul_all
-- name    : GlobalTheory.GrCl.plk_smul_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:30.358324+00:00
-- url     : https://prove2.me/theorems/90af6088-1bef-52ce-8ad9-6b4cee856d9f
-- title:
--   Gr Cl: plk smul all
-- statement:
--   The Gr Cl construction uses the plk smul all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierIndependentSpanIff.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierIndependentSpanIff.lean#L15-L23

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependentStatement
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIff
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
open GlobalTheory.ProjSpace (pt_eq_pt_iff pt_str span_range_eq_top_iff_ne_zero)

theorem GlobalTheory.GrCl.plk_smul_all {S : Type} [CommRing S] {M k : ℕ} (u : S) (v : Fin k → Fin (M + 1) → S) :
    plk (fun l => u • v l) id = u ^ k • plk v id := by sorry
