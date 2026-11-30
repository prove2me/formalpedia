-- Prove2me | Theorems.hex_be.hex_7f.Thm_GlobalTheory_TripleResidual_tameOff_all
-- name    : GlobalTheory.TripleResidual.tameOff_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:21:53.580205+00:00
-- url     : https://prove2.me/theorems/be7f0ebe-5d1e-50a2-a1db-6425e589c670
-- title:
--   Triple Residual: tame Off all
-- statement:
--   The Triple Residual construction uses the tame Off all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeneralAdmissibleOfIrreducibilityStmt.lean#L198-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeneralAdmissibleOfIrreducibilityStmt.lean#L198-L220

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfTraceEq
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleResidual
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps GalE toFb)
open scoped Pointwise
variable {D : D7} (Y : NTw D.R D.host D.what₂ D.LL0 D.nd)

theorem GlobalTheory.TripleResidual.tameOff_all {l : ℕ} [Fact l.Prime] {k : Fin 2} (hl : l ≠ D.host.g k)
    {ρ : GalE D →* GL (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)} {χ : GalE D →* (Formalism.CyclotomicNorms.Fbar l)ˣ}
    (ho : IsOpen (ρ.ker : Set (GalE D)))
    (hρ : ∀ v, ∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)),
      ((ρ (cConj Y s) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)).charpoly =
        ((ρ s⁻¹ : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)).charpoly)
    (hχ : ∀ v, ∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)), χ (cConj Y s) = (χ s)⁻¹)
    (h : ∀ v, TameOff ρ χ (D.nd.plOm.1 (D.naut.plGw k v)))
    {w : PlE D.host} (hw : w ∈ placesOver D.host.E (D.host.g k)) {A : ValuationSubring D.nd.Om}
    (hA : IsPlaceOver A w) : TameOff ρ χ A := by sorry
