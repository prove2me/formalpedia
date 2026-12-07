-- Prove2me | Theorems.hex_84.hex_c3.Thm_GlobalTheory_LeviLoc_smul_locIdele_sub_one
-- name    : GlobalTheory.LeviLoc.smul_locIdele_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:29.990657+00:00
-- url     : https://prove2.me/theorems/84c34a0b-133e-58a4-88dc-bd62289ad1a8
-- title:
--   Levi Loc: smul loc Idele sub one
-- statement:
--   The Levi Loc construction uses the smul loc Idele sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaGoodPlaceLattice.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaGoodPlaceLattice.lean#L13-L28

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviLoc.smul_locIdele_sub_one {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (y : (w.adicCompletion E)ˣ) (u : AF F) (hu : evFin F v u = 0) :
    u • ((locIdele F w y : AE F E) - 1) = 0 := by sorry
