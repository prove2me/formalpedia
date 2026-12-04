-- Prove2me | Theorems.hex_50.hex_30.Thm_GlobalTheory_RatCls_tensEquiv_apply
-- name    : GlobalTheory.RatCls.tensEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:43:16.733647+00:00
-- url     : https://prove2.me/theorems/50306b23-6965-5e00-aea7-e6a095cc6b13
-- title:
--   Rat Cls: tens Equiv apply
-- statement:
--   The Rat Cls construction uses the tens Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormClassOfRationalIsometryTraceForm.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormClassOfRationalIsometryTraceForm.lean#L59-L60

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.RatCls
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} (P : PPol σ n)

theorem GlobalTheory.RatCls.tensEquiv_apply (φ : Fld P ≃ₗ[E] (Fin n → E)) (z : F ⊗[F] Fld P) (i : Fin n) :
    tensEquiv P φ z i = inclR F (φ (Algebra.TensorProduct.lid F (Fld P) z) i) := by sorry
