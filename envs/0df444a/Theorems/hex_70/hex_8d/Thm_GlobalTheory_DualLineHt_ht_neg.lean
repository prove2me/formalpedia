-- Prove2me | Theorems.hex_70.hex_8d.Thm_GlobalTheory_DualLineHt_ht_neg
-- name    : GlobalTheory.DualLineHt.ht_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:49:23.480696+00:00
-- url     : https://prove2.me/theorems/708d71be-01d7-5435-861d-7548ec68007b
-- title:
--   Dual Line Ht: ht neg
-- statement:
--   The Dual Line Ht construction uses the ht neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L87-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L87-L113

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunction
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFinite
import Definitions.hex_ad.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLineHeightNeg
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.DualLineHt
open Classical

theorem GlobalTheory.DualLineHt.ht_neg {D : D7} (O : Setup D) (hO : O.Core) (c : O.s.Comp) (z : (O.var c).X)
    (hz : IsClosed ({z} : Set (O.var c).X)) (w : Sym D.host.E →₀ ℤ)
    (hS : (Function.support fun v : HeightOneSpectrum (𝓞 D.what₂.LL) => if h : Nonempty (TrueGeo.Ext v) then
        ∑ᶠ (y : AlgPt (O.var c)) (_ : below y.1 = z), (O.adl0 c w).lg v h.some y else 0).Finite) :
    (O.adl0 c (-w)).ht z = -(O.adl0 c w).ht z := by sorry
