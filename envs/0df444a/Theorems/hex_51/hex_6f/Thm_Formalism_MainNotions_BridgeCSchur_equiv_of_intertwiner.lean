-- Prove2me | Theorems.hex_51.hex_6f.Thm_Formalism_MainNotions_BridgeCSchur_equiv_of_intertwiner
-- name    : Formalism.MainNotions.BridgeCSchur.equiv_of_intertwiner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:52:47.291708+00:00
-- url     : https://prove2.me/theorems/516ffb3c-0974-5620-bab8-7bc1bb0b0c78
-- title:
--   Bridge CSchur: equiv of intertwiner
-- statement:
--   The Bridge CSchur construction uses the equiv of intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L431-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L431-L531

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)} {ρ' : G → (H' →L[ℂ] H')}

theorem Formalism.MainNotions.BridgeCSchur.equiv_of_intertwiner (h : SqRep μ ρ) (h' : SqRep μ ρ')
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirr' : ∀ S : Submodule ℂ H', IsClosed (S : Set H') → (∀ g, ∀ v ∈ S, ρ' g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (B : H' →L[ℂ] H) (htw : ∀ a w', B (ρ' a w') = ρ a (B w')) (hB : B ≠ 0) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g v, U (ρ g v) = ρ' g (U v) := by sorry
