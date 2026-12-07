-- Prove2me | Theorems.hex_8d.hex_67.Thm_GlobalTheory_LineFrame_twAbs_locIdele
-- name    : GlobalTheory.LineFrame.twAbs_locIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:46:30.455843+00:00
-- url     : https://prove2.me/theorems/8d67aa3e-ea63-576a-82d3-d252d8daa522
-- title:
--   Line Frame: tw Abs loc Idele
-- statement:
--   The Line Frame construction uses the tw Abs loc Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L67-L83

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_ca.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExists
import Definitions.hex_aa.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnit
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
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
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.LineFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LineFrame.twAbs_locIdele {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (χ : Chr F E) (s : ℝ) {v : Pl F} (t : E →ₐ[F] Fv F v)
    (x : ((splitPrime t).adicCompletion E)ˣ) :
    ((GlobalTheory.CtTyp.twAbs χ s (locIdele F (splitPrime t) x) : ℂˣ) : ℂ) =
      (chrW χ t (locY t x) : ℂ) * (absPow (Fv F v) (s : ℂ) (locY t x) : ℂ) := by sorry
