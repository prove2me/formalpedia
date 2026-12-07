-- Prove2me | Theorems.hex_7b.hex_5a.Thm_GlobalTheory_LineFrame_locIdele_eq_idl
-- name    : GlobalTheory.LineFrame.locIdele_eq_idl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:46:32.385858+00:00
-- url     : https://prove2.me/theorems/7b5a548b-d07a-5c44-b7f8-91f58cf9ffae
-- title:
--   Line Frame: loc Idele eq idl
-- statement:
--   The Line Frame construction uses the loc Idele eq idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocIdeleEqIdl.lean#L59-L65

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

theorem GlobalTheory.LineFrame.locIdele_eq_idl {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {v : Pl F} (t : E →ₐ[F] Fv F v)
    (x : ((splitPrime t).adicCompletion E)ˣ) : locIdele F (splitPrime t) x = GlobalTheory.JacGeom.idl h t (locY t x, 1) := by sorry
