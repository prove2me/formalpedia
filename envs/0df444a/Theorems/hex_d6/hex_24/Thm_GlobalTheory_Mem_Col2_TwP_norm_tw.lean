-- Prove2me | Theorems.hex_d6.hex_24.Thm_GlobalTheory_Mem_Col2_TwP_norm_tw
-- name    : GlobalTheory.Mem.Col2.TwP.norm_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:06:49.315485+00:00
-- url     : https://prove2.me/theorems/d6246b22-7538-5776-a231-34eea5afbc4a
-- title:
--   Tw P: norm tw
-- statement:
--   The Tw P construction uses the norm tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsXTupleChainOfLevelReading.lean#L49-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsXTupleChainOfLevelReading.lean#L49-L77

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

theorem GlobalTheory.Mem.Col2.TwP.norm_tw : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), ∀ {bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} (K : ClassesAtPrimes (I.fm l u a) bad) {okW : (I.rec7 l Z).what₂.places.Pl → Prop} (V : ValuationAtPrimes K okW), (∀ z, V.eW z = GlobalTheory.Mem.Col2.TwP.eWt I l Z u a z) → NormPTieG V := by sorry
