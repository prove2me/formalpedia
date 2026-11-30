-- Prove2me | Theorems.hex_61.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Giv_centre_mem_of_coords
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.centre_mem_of_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:00.596133+00:00
-- url     : https://prove2.me/theorems/61debbef-743a-5a35-9537-10d8a4b4500c
-- title:
--   Giv: centre mem of coords
-- statement:
--   The Giv construction uses the centre mem of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L179-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L179-L197

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]

theorem GlobalTheory.CompanionTheory.Ar.Giv.centre_mem_of_coords {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {k : Type} [Field k]
    {ρ : 𝓞 K →+* k} {π : 𝓞 K} {y₀ : Fin i → K} {m : ℕ} {g : Fin m → Fin i → K}
    {α : T → k} {M : T → Fin (m + 1) → k} (hco : IsExcCoords F F' b b' ρ π y₀ g α M) (t : T) :
    C (a t) * graphFirst t ∈ linPrime α M := by sorry
