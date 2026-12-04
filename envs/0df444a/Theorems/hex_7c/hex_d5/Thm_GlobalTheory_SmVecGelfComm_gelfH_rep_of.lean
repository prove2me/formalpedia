-- Prove2me | Theorems.hex_7c.hex_d5.Thm_GlobalTheory_SmVecGelfComm_gelfH_rep_of
-- name    : GlobalTheory.SmVecGelfComm.gelfH_rep_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:19:33.503478+00:00
-- url     : https://prove2.me/theorems/7cd5eacf-a916-525c-bbe3-c3260083df2a
-- title:
--   Sm Vec Gelf Comm: gelf H rep of
-- statement:
--   The Sm Vec Gelf Comm construction uses the gelf H rep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantActionCommuteUnitaryRepSmooth.lean#L151-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantActionCommuteUnitaryRepSmooth.lean#L151-L173

import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_99.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinearStatement
import Definitions.hex_01.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionCommuteUnitaryRepSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmVec Matrix
noncomputable section
open GlobalTheory GlobalTheory.SmVecGelfComm
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SmVecGelfComm.gelfH_rep_of (hG : IsUnit G) (hh : Gᴴ = G) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π)
    (hl : ∀ w ∈ smSub G π, RealLin G π w) (k : ℕ) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH G)
    {w : H} (hw : w ∈ smSub G π) : gelfH G π k (π g w) = π g (gelfH G π k w) := by sorry
