-- Prove2me | Theorems.hex_96.hex_dd.Thm_GlobalTheory_Mem_Col2_TwP_weightedInner_twisted
-- name    : GlobalTheory.Mem.Col2.TwP.weightedInner_twisted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:04:43.384716+00:00
-- url     : https://prove2.me/theorems/96dd807a-6290-5ed5-a88e-d0c1765aa3fe
-- title:
--   Tw P: weighted Inner twisted
-- statement:
--   The Tw P construction uses the weighted Inner twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsXTupleChainOfLevelReading.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsXTupleChainOfLevelReading.lean#L18-L46

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_86.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsWeightEqParameterSubRhoStatement
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainComplexFormsEqAlgebraicModularFormsStatement
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainFormsRationalIffFrameValuesStatement
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleIntegralFormsRowPlaceByPlaceStatement
import Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsXTupleChainOfLevelReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Col2.TwP.weightedInner_twisted : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), ∀ (o : Formalism.L2.Forms.FrP (I.rec7 l Z)), o.IsON → ∀ (z z' : (I.per l u a).Wrow) (Pc Qc : (I.fm l u a).clsP → MvPolynomial ((I.rec7 l Z).what₂.Tau × Fin ((I.rec7 l Z).R.N (I.rec7 l Z).R.m - 1) × Fin ((I.rec7 l Z).R.N (I.rec7 l Z).R.m - 1)) ℂ), (∀ c, Pc c ∈ CSpan (I.fm l u a).sg) → (∀ c, Qc c ∈ CSpan (I.fm l u a).sg) → (∀ c, GlobalTheory.Mem.Col2.TwP.eWt I l Z u a z c = fnOf _ (shiftOf (sgTG (I.fm l u a))) (fun τ => (o.1 τ)⁻¹) (Pc c)) → (∀ c, GlobalTheory.Mem.Col2.TwP.eWt I l Z u a z' c = fnOf _ (shiftOf (sgTG (I.fm l u a))) (fun τ => (o.1 τ)⁻¹) (Qc c)) → (I.fm l u a).ipP z z' = ∑ c, ((Nat.card ((I.fm l u a).stabilizer₂ c) : ℕ) : ℂ)⁻¹ * nfAll (I.fm l u a).sg (Qc c) (Pc c) := by sorry
