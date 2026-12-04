-- Prove2me | Theorems.hex_d5.hex_ae.Thm_GlobalTheory_GoodTypes_seriesConj_of_labTie
-- name    : GlobalTheory.GoodTypes.seriesConj_of_labTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:02:23.565485+00:00
-- url     : https://prove2.me/theorems/d5aea711-b0b1-5f47-8ff2-c8f84c71af8c
-- title:
--   Good Types: series Conj of lab Tie
-- statement:
--   The Good Types construction uses the series Conj of lab Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentStarCompatibleOfLabellingAgree.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentStarCompatibleOfLabellingAgree.lean#L11-L14

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Definitions.hex_99.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.GoodTypes

theorem GlobalTheory.GoodTypes.seriesConj_of_labTie : Green → ∀ (D : D7) (L : ∀ k, LabelDatum (D.host.g k)), LabTie D L →
    GlobalTheory.GoodTypes.SeriesConj D := by sorry
