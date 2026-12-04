-- Prove2me | Theorems.hex_b5.hex_62.Thm_Formalism_IndefR_Seed_FrmC_frMat_solve
-- name    : Formalism.IndefR.Seed.FrmC.frMat_solve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:54.396429+00:00
-- url     : https://prove2.me/theorems/b5620a38-1833-5d14-9767-ccdc2a1183c9
-- title:
--   Frm C: fr Mat solve
-- statement:
--   The Frm C construction uses the fr Mat solve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L555-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L555-L601

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
include n

theorem Formalism.IndefR.Seed.FrmC.frMat_solve (hn : n = a + c) (hka : k ≤ a) (h12 : l1 + l2 = 1) (hsc0 : ∀ i, sc i ≠ 0) (hpz0 : pz ≠ 0)
    (hl1 : l1 ∈ O) (hl2 : l2 ∈ O) (hpzU : pz⁻¹ ∈ O) (hscU : ∀ i, (sc i)⁻¹ ∈ O) (b : Fin n) :
    ∃ v : Fin n → E, (∀ cc, v cc ∈ O) ∧ (frMat n k a c l1 l2 sc pz).mulVec v = Pi.single b 1 := by sorry
