-- Prove2me | Theorems.hex_c1.hex_ab.Thm_GlobalTheory_EtProj_Transv_frac_smul_deg
-- name    : GlobalTheory.EtProj.Transv.frac_smul_deg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:06:39.446065+00:00
-- url     : https://prove2.me/theorems/c1ab51ec-c3a2-5712-8bf9-d01be37a7e14
-- title:
--   Transv: frac smul deg
-- statement:
--   The Transv construction uses the frac smul deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFormsTransversalAtComplexPoints.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFormsTransversalAtComplexPoints.lean#L47-L60

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_90.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsVanishingComplexPointsFullJetsStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicSardShiftedFunctionsRegularZerosStatement
import Definitions.hex_cb.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteComplexPointsTransversalZerosStatement
import Definitions.hex_d7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqTopOfForallComplexPointsMemOpensStatement
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RatioSpanCotangentChangeDenominatorStatement
import Definitions.hex_d1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsProjFormNonvanishingGenericPointComplexPoiStatement
import Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsTransversalAtComplexPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.EtProj GlobalTheory.EtProj.Transv
open GlobalTheory.ProjSpace GlobalTheory.ProjFrac

theorem GlobalTheory.EtProj.Transv.frac_smul_deg {N n : ℕ} (V : (PSpace ℂ N).Opens) (f g : MvPolynomial (Fin (N + 1)) ℂ)
    (hf : f ∈ grading ℂ N n) (hg : g ∈ grading ℂ N n) (hV : V ≤ Proj.basicOpen (grading ℂ N) g) (c : ℂ)
    (hcf : c • f ∈ grading ℂ N n) :
    frac (grading ℂ N) V (c • f) g hcf hg hV = algebraMap ℂ Γ(PSpace ℂ N, V) c * frac (grading ℂ N) V f g hf hg hV := by sorry
