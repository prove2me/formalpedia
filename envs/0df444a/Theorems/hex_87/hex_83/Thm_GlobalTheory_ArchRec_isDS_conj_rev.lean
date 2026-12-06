-- Prove2me | Theorems.hex_87.hex_83.Thm_GlobalTheory_ArchRec_isDS_conj_rev
-- name    : GlobalTheory.ArchRec.isDS_conj_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:52.333105+00:00
-- url     : https://prove2.me/theorems/87831bc1-e978-530b-9cb9-31dda8e626ba
-- title:
--   Arch Rec: is DS conj rev
-- statement:
--   The Arch Rec construction uses the is DS conj rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsDiscreteSeriesConjugateReverseContragredient.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsDiscreteSeriesConjugateReverseContragredient.lean#L9-L10

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_0f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesConjugateReverseContragredient
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec

theorem GlobalTheory.ArchRec.isDS_conj_rev : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Mn n → (H →L[ℂ] H)), IsDS ε lam σ → IsDS (fun a => ε a.rev) (fun a => -lam a.rev) (fun g => σ ((g.map (starRingEnd ℂ)).submatrix Fin.rev Fin.rev)) := by sorry
