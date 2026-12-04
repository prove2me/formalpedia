-- Prove2me | Theorems.hex_51.hex_88.Thm_GlobalTheory_AdeleCharProd_ofInt_single
-- name    : GlobalTheory.AdeleCharProd.ofInt_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:18.607934+00:00
-- url     : https://prove2.me/theorems/518843e7-3df6-502a-a659-9dcd314f31ce
-- title:
--   Adele Char Prod: of Int single
-- statement:
--   The Adele Char Prod construction uses the of Int single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L29-L39

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem GlobalTheory.AdeleCharProd.ofInt_single (v : HeightOneSpectrum (𝓞 F)) (t : HeightOneSpectrum.adicCompletionIntegers F v) :
    ofInt (Pi.single v t) = singleFin v (t : Fv F v) := by sorry
