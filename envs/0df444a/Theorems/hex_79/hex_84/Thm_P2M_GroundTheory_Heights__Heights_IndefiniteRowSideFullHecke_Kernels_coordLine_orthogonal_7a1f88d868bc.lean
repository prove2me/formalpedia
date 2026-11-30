-- Prove2me | Theorems.hex_79.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLine_orthogonal_7a1f88d868bc
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLine_orthogonal_7a1f88d868bc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:52.712078+00:00
-- url     : https://prove2.me/theorems/79847dd1-a878-4023-8667-1b31aca1a9c4
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Line orthogonal 7a1f88d868bc: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Line ort
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Line orthogonal 7a1f88d868bc construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Line orthogonal 7a1f88d868bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/SingleMemIdealLattice.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/SingleMemIdealLattice.lean#L72-L83

import Mathlib
import Definitions.hex_11.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_LatticeBundleObjects
import Definitions.hex_59.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsMore
import Definitions.hex_8e.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsTer
import Definitions.hex_8a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsBis
import Definitions.hex_ee.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemIdealLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
open NumberField NumberField.ComplexEmbedding Matrix GroundTheory.Heights₂.Heights TensorProduct
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLine_orthogonal_7a1f88d868bc {n : ℕ} (a : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (d : (K →+* ℂ) → Fin n → ℝ) (hd : ∀ σ x, 0 < d σ x) (hc : ∀ σ x, d (conjugate σ) x = d σ x) :
    IsOrthogonalFamily (latticeBundle a d hd hc) (coordLine a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Kernels».«coordLine_orthogonal» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLine_orthogonal_7a1f88d868bc
