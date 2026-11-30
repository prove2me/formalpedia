-- Prove2me | Theorems.hex_66.hex_f9.Thm_GlobalTheory_Doubling_map_extUnit_self
-- name    : GlobalTheory.Doubling.map_extUnit_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:24.210478+00:00
-- url     : https://prove2.me/theorems/66f9e258-7119-5baa-8209-eb9cf3fb8680
-- title:
--   Doubling: map ext Unit self
-- statement:
--   The Doubling construction uses the map ext Unit self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceTensorProductFiniteExtension.lean#L293-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceTensorProductFiniteExtension.lean#L293-L296

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AlgebraMapNormTensorEqProdConjugates
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.Doubling.map_extUnit_self {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R' →ₐ[F] R)
    (j : R →ₗ[F] R') (hj : ∀ a b, j (a * b) = j a * j b) (h : ∀ a, φ (j a) = a) (y : (R ⊗[F] E)ˣ) :
    Algebra.TensorProduct.map φ (AlgHom.id F E) (extUnit j hj y).1 = y.1 := by sorry
