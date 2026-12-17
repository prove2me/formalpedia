-- Prove2me | Theorems.hex_87.hex_99.Thm_GlobalTheory_Mean4O_pn_met_mul_neg
-- name    : GlobalTheory.Mean4O.pn_met_mul_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:36:22.941079+00:00
-- url     : https://prove2.me/theorems/87992081-09d6-50a2-835b-d38ddb59c79f
-- title:
--   Mean4 O: pn met mul neg
-- statement:
--   The Mean4 O construction uses the pn met mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L36-L52

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.Mean4O.pn_met_mul_neg {Φ : s.Flag} {k : s.Comp} {σ : D.what₂.LL →+* ℂ} (G : EigMet s.T.Z (embOf κ.e σ))
    (n : Letter S.Dw → ℤ) {z : Pts (Φ.C k).Y σ} {f : (Φ.C k).Y.Fn} (hf : (divOf (Φ.C k) n).GeneratesAt (under z) f) :
    (cxSt _).pn _ σ _ ((Φ.C k).met G n) ((cxSt _).cx _ σ f) z *
      (cxSt _).pn _ σ _ ((Φ.C k).met G (-n)) ((cxSt _).cx _ σ f⁻¹) z = 1 := by sorry
