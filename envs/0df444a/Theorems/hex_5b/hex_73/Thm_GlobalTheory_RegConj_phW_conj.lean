-- Prove2me | Theorems.hex_5b.hex_73.Thm_GlobalTheory_RegConj_phW_conj
-- name    : GlobalTheory.RegConj.phW_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:04.980754+00:00
-- url     : https://prove2.me/theorems/5b73a08c-b6c4-5777-bdb1-cb1f056582d0
-- title:
--   Reg Conj: ph W conj
-- statement:
--   The Reg Conj construction uses the ph W conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularMetricConjugationInvariant.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularMetricConjugationInvariant.lean#L37-L46

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoCompConj
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegConj
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.RegConj.phW_conj (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) {σ σ' : D.what₂.LL →+* ℂ} (u : D.what₂.Tau → Fin N → ℝ)
    {p : Pts (Φ.C k).Y σ} {p' : Pts (Φ.C k).Y σ'} (e : p'.1 = spMap (starRingEnd ℂ) ≫ p.1) :
    phW (metsOf x Φ) (refMet x Φ) k σ' u p' = phW (metsOf x Φ) (refMet x Φ) k σ u p := by sorry
