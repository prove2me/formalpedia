-- Prove2me | Theorems.hex_ac.hex_4c.Thm_GlobalTheory_GaugeEx_FibExist_exists_fibreFamily_ainf
-- name    : GlobalTheory.GaugeEx.FibExist.exists_fibreFamily_ainf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:53:59.020249+00:00
-- url     : https://prove2.me/theorems/ac4cc0d3-36f6-52ce-b7b1-0a59b7ae305c
-- title:
--   Fib Exist: exists fibre Family ainf
-- statement:
--   The Fib Exist construction uses the exists fibre Family ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L399-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L399-L429

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist

theorem GlobalTheory.GaugeEx.FibExist.exists_fibreFamily_ainf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (μ : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (ν : Measure (Ainf F)), 1 ≤ M → IsHermND σ J → μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∃ fib : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E), IsFibreFamily μ (fun X => qR (Ainf F) σ J (X 0)) id Set.univ ν {c : Ainf F | ∀ w, c w ≠ 0} fib := by sorry
