-- Prove2me | Theorems.hex_49.hex_e5.Thm_GlobalTheory_CompanionTheory_CellCongr_smInd_conj
-- name    : GlobalTheory.CompanionTheory.CellCongr.smInd_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:06:40.221087+00:00
-- url     : https://prove2.me/theorems/49e5a33c-6b0c-5ad7-aeaa-3c6f769b6554
-- title:
--   Cell Congr: sm Ind conj
-- statement:
--   The Cell Congr construction uses the sm Ind conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L93-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L93-L118

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {F G V W : Type} [Field F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem GlobalTheory.CompanionTheory.CellCongr.smInd_conj {H H' : Subgroup G} {σ : Representation F H V} {τ : Representation F H' W} (y : G)
    (J : V ≃ₗ[F] W) (hH : ∀ p, p ∈ H ↔ y * p * y⁻¹ ∈ H')
    (hJ : ∀ (p : H) (q : H'), (q : G) = y * p * y⁻¹ → ∀ w, J (σ p w) = τ q (J w)) :
    Nonempty ((smInd H σ).Equiv (smInd H' τ)) := by sorry
