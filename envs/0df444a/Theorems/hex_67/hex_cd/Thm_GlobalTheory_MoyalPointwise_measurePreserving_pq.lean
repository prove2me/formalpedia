-- Prove2me | Theorems.hex_67.hex_cd.Thm_GlobalTheory_MoyalPointwise_measurePreserving_pq
-- name    : GlobalTheory.MoyalPointwise.measurePreserving_pq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:27:37.621636+00:00
-- url     : https://prove2.me/theorems/67cd8b34-0e41-56c0-9e12-81301f846bf4
-- title:
--   Moyal Pointwise: measure Preserving pq
-- statement:
--   The Moyal Pointwise construction uses the measure Preserving pq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerOrthogonalityRelation.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerOrthogonalityRelation.lean#L66-L76

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffContinuousRapidDecayStatement
import Definitions.hex_d2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.MoyalPointwise
open Complex
open scoped Real RealInnerProductSpace FourierTransform
variable {l : Type} [Fintype l]

theorem GlobalTheory.MoyalPointwise.measurePreserving_pq :
    MeasurePreserving (fun w : l ⊕ l → ℝ => (pPart w, qPart w)) volume volume ∧
      MeasurableEmbedding (fun w : l ⊕ l → ℝ => (pPart w, qPart w)) := by sorry
