-- Prove2me | Theorems.hex_c8.hex_44.Thm_GlobalTheory_T_seriesIdempotentStarCompatible_of_labelling_agree
-- name    : GlobalTheory.T.seriesIdempotentStarCompatible_of_labelling_agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:37:03.703261+00:00
-- url     : https://prove2.me/theorems/c84485b5-7c71-53a0-87cd-28b5532ef1e7
-- title:
--   T: series Idempotent Star Compatible of labelling agree
-- statement:
--   The T construction uses the series Idempotent Star Compatible of labelling agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentStarCompatibleOfLabellingAgreeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentStarCompatibleOfLabellingAgreeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_99.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgree
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgreeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seriesIdempotentStarCompatible_of_labelling_agree : Green → ∀ (D : D7) (L : ∀ k, LabelDatum (D.host.g k)), LabTie D L → GlobalTheory.GoodTypes.SeriesConj D := by sorry
