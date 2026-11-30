-- Prove2me | Theorems.hex_74.hex_50.Thm_GlobalTheory_volume_fundamentalDomain_eq_inv_det_of_unimodular
-- name    : GlobalTheory.volume_fundamentalDomain_eq_inv_det_of_unimodular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:00.149169+00:00
-- url     : https://prove2.me/theorems/7450ac63-30d6-56d3-a725-45c5b5b20a4e
-- title:
--   Global Theory: volume fundamental Domain eq inv det of unimodular
-- statement:
--   The Global Theory construction uses the volume fundamental Domain eq inv det of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeFundamentalDomainHermitian.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeFundamentalDomainHermitian.lean#L9-L32

import Mathlib
import Definitions.hex_18.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_VolumeFundamentalDomainStdRealBasis
import Definitions.hex_2b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory

theorem GlobalTheory.volume_fundamentalDomain_eq_inv_det_of_unimodular :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ)
      (Ef : LinearMap.BilinForm ℤ Λ) (Fd : Set (Fin g → ℂ)),
      Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.PosDef →
      (∀ a b : Λ, (Ef a b : ℝ) = ((a : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (b : Fin g → ℂ))).im) →
      Function.Bijective Ef → IsAddFundamentalDomain Λ Fd volume →
      volume Fd = ENNReal.ofReal (1 / Hm.det.re) := by sorry
