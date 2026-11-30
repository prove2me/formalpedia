-- Prove2me | Theorems.hex_a5.hex_d2.Thm_PositivityTheory_KB_PrimeModuloFree_th_zc
-- name    : PositivityTheory.KB.PrimeModuloFree.th_zc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:40.027305+00:00
-- url     : https://prove2.me/theorems/a5d20cf5-5718-56af-bfc5-821c5b9983df
-- title:
--   Prime Modulo Free: th zc
-- statement:
--   The Prime Modulo Free construction uses the th zc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/SBStarOf.lean#L57-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/SBStarOf.lean#L57-L82

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
import Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PrimeModuloFree
open LargePrimeDiscriminant

theorem PositivityTheory.KB.PrimeModuloFree.th_zc {k : ℕ} (θ : ∀ (G : Type) [Group G], LinearMap.ker (bd G k) →ₗ[ℝ] ℝ ⊗[ℤ] grpH G (k + 1))
    (hθn : ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (z : LinearMap.ker (bd G k)) (z' : LinearMap.ker (bd H k)),
      z'.1 = cmap f (k + 1) z.1 → θ H z' = LinearMap.baseChange ℝ (grpHMap f (k + 1)).hom (θ G z))
    (hC : SChain) (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n : ℕ} (z : Chn (GL (Fin n) R) (k + 1))
    (hz : IsCyc z) (x : grpH (GL (Fin n) R) (k + 1)) (hx : θ _ ⟨z, hz⟩ = (1 : ℝ) ⊗ₜ x) :
    ∀ t, θ _ ⟨zc R hl z t, isCyc_zc hC R hl hz t⟩ = (1 : ℝ) ⊗ₜ zSeq R hl x t
  := by sorry
