-- Prove2me | Theorems.hex_9b.hex_b8.Thm_GlobalTheory_DualLineHt_valAt_inv_unit
-- name    : GlobalTheory.DualLineHt.valAt_inv_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:47:20.345484+00:00
-- url     : https://prove2.me/theorems/9bb855f0-0299-5676-afe8-c4a9c4cb123e
-- title:
--   Dual Line Ht: val At inv unit
-- statement:
--   The Dual Line Ht construction uses the val At inv unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L80-L83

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

theorem GlobalTheory.DualLineHt.valAt_inv_unit {F : Type} [Field F] {Y : Var F} {K : Type} [Field K] (p : Sp K ⟶ Y.X) {u : Y.Fn}
    (hu : UnitAt (below p) u) : valAt p u⁻¹ = (valAt p u)⁻¹ := by sorry
