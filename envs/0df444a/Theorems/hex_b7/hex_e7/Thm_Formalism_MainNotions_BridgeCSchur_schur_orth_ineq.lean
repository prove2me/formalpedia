-- Prove2me | Theorems.hex_b7.hex_e7.Thm_Formalism_MainNotions_BridgeCSchur_schur_orth_ineq
-- name    : Formalism.MainNotions.BridgeCSchur.schur_orth_ineq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:33.242237+00:00
-- url     : https://prove2.me/theorems/b7e76758-f33d-403b-8b70-3991f36ecac1
-- title:
--   Bridge CSchur: schur orth ineq
-- statement:
--   The Bridge CSchur construction uses the schur orth ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L533-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L533-L541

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

theorem Formalism.MainNotions.BridgeCSchur.schur_orth_ineq [μ.IsMulLeftInvariant] (h : SqRep μ ρ) (h' : SqRep μ ρ')
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirr' : ∀ S : Submodule ℂ H', IsClosed (S : Set H') → (∀ g, ∀ v ∈ S, ρ' g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hne : ¬ ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g v, U (ρ g v) = ρ' g (U v)) (v w : H) (v' w' : H') :
    ∫ g, ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ' g v'⟫_ℂ ∂μ = 0 := by sorry
