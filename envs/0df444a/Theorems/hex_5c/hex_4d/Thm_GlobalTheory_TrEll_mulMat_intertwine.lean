-- Prove2me | Theorems.hex_5c.hex_4d.Thm_GlobalTheory_TrEll_mulMat_intertwine
-- name    : GlobalTheory.TrEll.mulMat_intertwine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:19:26.5623+00:00
-- url     : https://prove2.me/theorems/5c4db8ed-261f-56ae-90d8-28c6c8c549ea
-- title:
--   Tr Ell: mul Mat intertwine
-- statement:
--   The Tr Ell construction uses the mul Mat intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L117-L122

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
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
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TrEll.mulMat_intertwine {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) (c : k ⊗[F] Fld P) (hc : ∀ y, G *ᵥ φ y = φ' (c * y))
    (u : k ⊗[F] Fld P) : G * mulMat φ u = mulMat φ' u * G := by sorry
