-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_TrUnitLat_stab_torEmb_iff
-- name    : GlobalTheory.TrUnitLat.stab_torEmb_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:46:14.723478+00:00
-- url     : https://prove2.me/theorems/4b80bd32-4275-55e3-8176-4990ca71c624
-- title:
--   Tr Unit Lat: stab tor Emb iff
-- statement:
--   The Tr Unit Lat construction uses the stab tor Emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyUnitClassRealizedByLatticeIsometry.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyUnitClassRealizedByLatticeIsometry.lean#L37-L57

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExtStatement
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerateStatement
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometryStatement
import Definitions.hex_da.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyLocalIntegersIffPowerBasisCoordsAllStatement
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitClassRealizedByLatticeIsometry
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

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
open GlobalTheory GlobalTheory.TrUnitLat

theorem GlobalTheory.TrUnitLat.stab_torEmb_iff : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r n : ℕ) (P : PPol σ r) (v : HeightOneSpectrum (𝓞 F)) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) (x : Fv F v ⊗[F] Fld P) (φ : (Fv F v ⊗[F] Fld P) ≃ₗ[Fv F v ⊗[F] E] (Fin n → Fv F v ⊗[F] E)) (h : IsIsom P (Fv F v) J x φ), (∀ y, y ∈ intLoc F (Fld P) v ↔ φ y ∈ latLoc F L v) → ∀ t, torEmb h t ∈ stabLoc σ J L v ↔ t ∈ stabLoc (star' P) (one₁ P) (stdLattice (Fld P) 1) v := by sorry
