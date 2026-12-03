-- Prove2me | Theorems.hex_da.hex_de.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_classKernel_mul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:23:07.703645+00:00
-- url     : https://prove2.me/theorems/dadefc22-aee1-53f7-bb22-21c513d676b0
-- title:
--   Non Field Type Vanishing Alt: class Kernel mul
-- statement:
--   The Non Field Type Vanishing Alt construction uses the class Kernel mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/NonFieldTypeVanishing.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/NonFieldTypeVanishing.lean#L29-L40

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.Orb NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms (plusAlg genAlg)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH NoFixed radical)
open Formalism.UG (cT)
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt
variable {G : Type} [Group G]

theorem GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel_mul {Γ : Subgroup G} (γ : G) (f : G → ℂ) {g : G} (hg : g ∈ Γ) (x : G) :
    classKernel Γ γ f (g * x) = classKernel Γ γ f x := by sorry
