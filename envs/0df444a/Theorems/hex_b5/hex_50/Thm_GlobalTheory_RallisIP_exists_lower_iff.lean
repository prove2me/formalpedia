-- Prove2me | Theorems.hex_b5.hex_50.Thm_GlobalTheory_RallisIP_exists_lower_iff
-- name    : GlobalTheory.RallisIP.exists_lower_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:01.916221+00:00
-- url     : https://prove2.me/theorems/b5506b66-6333-5d0f-86c7-dd3991e2f038
-- title:
--   Rallis IP: exists lower iff
-- statement:
--   The Rallis IP construction uses the exists lower iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean#L75-L76

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RallisIP
variable {D : D7} {A B : HSp D}

theorem GlobalTheory.RallisIP.exists_lower_iff {i : ℕ} : (∃ B' : HSp D, IsWittLower B B' i ∧ B'.SigOK) ↔ i ≤ Formalism.MainNotions.SchurIrreducible.wittIdx B := by sorry
