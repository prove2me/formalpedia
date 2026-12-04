-- Prove2me | Theorems.hex_ba.hex_c0.Thm_GlobalTheory_Mem_AnisoQuotient_isIntegral_hform
-- name    : GlobalTheory.Mem.AnisoQuotient.isIntegral_hform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:13:40.477935+00:00
-- url     : https://prove2.me/theorems/bac029c0-b143-5413-aed9-01dcb6daf18e
-- title:
--   Aniso Quotient: is Integral hform
-- statement:
--   The Aniso Quotient construction uses the is Integral hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L155-L163

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}
variable {σ : E →+* E}
omit [NumberField E]

theorem GlobalTheory.Mem.AnisoQuotient.isIntegral_hform {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {N : ℤ} (hN : ∀ a b, IsIntegral ℤ ((N : E) * J a b))
    {x y : Fin n → E} (hx : ∀ a, IsIntegral ℤ (x a)) (hy : ∀ a, IsIntegral ℤ (y a)) :
    IsIntegral ℤ ((N : E) * Formalism.UG.hform σ J x y) := by sorry
