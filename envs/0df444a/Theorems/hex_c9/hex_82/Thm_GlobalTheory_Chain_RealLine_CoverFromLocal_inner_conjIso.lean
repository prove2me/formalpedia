-- Prove2me | Theorems.hex_c9.hex_82.Thm_GlobalTheory_Chain_RealLine_CoverFromLocal_inner_conjIso
-- name    : GlobalTheory.Chain.RealLine.CoverFromLocal.inner_conjIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:53:41.80983+00:00
-- url     : https://prove2.me/theorems/c982dff2-f5c6-5158-a171-ed066ccabd16
-- title:
--   Cover From Local: inner conj Iso
-- statement:
--   The Cover From Local construction uses the inner conj Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoverKFinitePairingOfRealIntertwiner.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoverKFinitePairingOfRealIntertwiner.lean#L62-L67

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_6c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoverKFinitePairingOfRealIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.Chain.RealIt.LocalFromCover
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealLine GlobalTheory.Chain.RealLine.CoverFromLocal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem GlobalTheory.Chain.RealLine.CoverFromLocal.inner_conjIso (U : E ≃ₗᵢ⋆[ℂ] F) (x y : E) : ⟪U y, U x⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
