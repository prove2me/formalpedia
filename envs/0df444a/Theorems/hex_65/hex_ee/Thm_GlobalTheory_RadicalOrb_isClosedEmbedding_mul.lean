-- Prove2me | Theorems.hex_65.hex_ee.Thm_GlobalTheory_RadicalOrb_isClosedEmbedding_mul
-- name    : GlobalTheory.RadicalOrb.isClosedEmbedding_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:23.977437+00:00
-- url     : https://prove2.me/theorems/65eee3ac-2bcd-5578-8f73-fff09bd7a0a8
-- title:
--   Radical Orb: is Closed Embedding mul
-- statement:
--   The Radical Orb construction uses the is Closed Embedding mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralGLZeroOfRadicalIntegrals.lean#L92-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralGLZeroOfRadicalIntegrals.lean#L92-L156

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_24.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegralsStatement
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}

theorem GlobalTheory.RadicalOrb.isClosedEmbedding_mul [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {ε : Matrix (Fin r) (Fin r) k} (hε : ε * ε = ε) {N T : Subgroup (GL (Fin r) k)}
    (hN : ∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) (hT : IsClosed (T : Set (GL (Fin r) k)))
    (hTε : ∀ t ∈ T, t.1 * ε = ε * t.1) :
    Topology.IsClosedEmbedding (fun p : N × T => (p.1 : GL (Fin r) k) * p.2) := by sorry
