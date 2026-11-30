-- Prove2me | Theorems.hex_bf.hex_0c.Thm_GlobalTheory_T_hermitian_lattice_covolume_nonneg
-- name    : GlobalTheory.T.hermitian_lattice_covolume_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:38:21.749543+00:00
-- url     : https://prove2.me/theorems/bf0c8e0a-e7db-5d50-acd2-384dfbb7a606
-- title:
--   T: hermitian lattice covolume nonneg
-- statement:
--   The T construction uses the hermitian lattice covolume nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeCovolumeNonnegStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeCovolumeNonnegStatement.lean#L11-L12

import Mathlib
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonneg
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_96.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonnegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_lattice_covolume_nonneg : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K), IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 → ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ), IsRatHerm K0 G X → ∀ N : Submodule (𝓞 K) (Fin n → K), N.FG → Formalism.HermitianLatticesTheory.IsIntegralLat (R := 𝓞 K) (hform G) N → 0 ≤ lcv X N := by sorry
