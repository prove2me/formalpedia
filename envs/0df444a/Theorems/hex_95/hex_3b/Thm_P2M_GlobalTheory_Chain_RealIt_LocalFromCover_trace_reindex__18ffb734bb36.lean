-- Prove2me | Theorems.hex_95.hex_3b.Thm_P2M_GlobalTheory_Chain_RealIt_LocalFromCover_trace_reindex__18ffb734bb36
-- name    : P2M_GlobalTheory_Chain_RealIt_LocalFromCover_trace_reindex__18ffb734bb36
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:04:19.141049+00:00
-- url     : https://prove2.me/theorems/953b9d62-c68b-58c4-aca3-86ddb1bc5b39
-- title:
--   P2 M Global Theory Chain Real It Local From Cover trace reindex  18ffb734bb36: P2 M Global Theory Chain Real It Local From Cover trace reindex  18ffb734bb36
-- statement:
--   The P2 M Global Theory Chain Real It Local From Cover trace reindex  18ffb734bb36 construction uses the P2 M Global Theory Chain Real It Local From Cover trace reindex  18ffb734bb36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalFockIntertwinerRealPlaceOfCoverContra.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalFockIntertwinerRealPlaceOfCoverContra.lean#L23-L25

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.LocalFromCover

theorem P2M_GlobalTheory_Chain_RealIt_LocalFromCover_trace_reindex__18ffb734bb36 {p q n : ℕ} (e : Ix p q ≃ Fin n) (Z : Mat p q) : (Matrix.reindex e e Z).trace = Z.trace := by sorry

alias «GlobalTheory».«Chain».«RealIt».«LocalFromCover».«trace_reindex'» := P2M_GlobalTheory_Chain_RealIt_LocalFromCover_trace_reindex__18ffb734bb36
