-- Prove2me | Theorems.hex_d3.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_coordTie_seg_equiv
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.coordTie_seg_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:47.2563+00:00
-- url     : https://prove2.me/theorems/d3ca865f-818e-5081-8455-b21d1a771220
-- title:
--   Graph: coord Tie seg equiv
-- statement:
--   The Graph construction uses the coord Tie seg equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeDeterminant.lean#L127-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeDeterminant.lean#L127-L142

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.coordTie_seg_equiv {K₀ K' K : Type} [Fintype K₀] [Fintype K'] [Fintype K] {J₀ : K₀ → Type} {J' : K' → Type}
    {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J' k)] (e : K₀ ⊕ K' ≃ K)
    (F : ∀ a, Sum.elim J₀ J' a ≃ J (e a)) (x₀ : (Σ k, J₀ k) → Ω) (w : (Σ k, J' k) → Ω) (y : (Σ k, J k) → Ω)
    (h₁ : ∀ k i, y ⟨e (.inl k), F (.inl k) i⟩ = x₀ ⟨k, i⟩)
    (h₂ : ∀ k i, y ⟨e (.inr k), F (.inr k) i⟩ = w ⟨k, i⟩)
    (h : CoordTie ℤ ξ (seg x₀)) (hw : ∀ (k : K') (p : Cpt ξ), ∃ i, InChart ξ (fun i' : J' k => w ⟨k, i'⟩) i p) :
    CoordTie ℤ ξ (seg y) := by sorry
