-- Prove2me | Theorems.hex_80.hex_36.Thm_GlobalTheory_PlaceCoordsF_placeAt_add
-- name    : GlobalTheory.PlaceCoordsF.placeAt_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:52:39.785937+00:00
-- url     : https://prove2.me/theorems/8036fd5c-ce24-57e6-937a-3eab5f009218
-- title:
--   Place Coords F: place At add
-- statement:
--   The Place Coords F construction uses the place At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousPlaceAt.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousPlaceAt.lean#L18-L22

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_11.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PlaceCoordsF
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PlaceCoordsF.placeAt_add (v : HeightOneSpectrum (𝓞 F)) (x y : Fv F v) :
    placeAt v (x + y) = placeAt v x + placeAt v y := by sorry
