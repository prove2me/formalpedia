-- Prove2me | Theorems.hex_6a.hex_83.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_newE_apply
-- name    : GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.newE_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:24:24.284844+00:00
-- url     : https://prove2.me/theorems/6a83a883-f086-58f6-a29e-805b1352c008
-- title:
--   point Objects transport along conjugation over fraction field: new E apply
-- statement:
--   The point Objects transport along conjugation over fraction field construction uses the new E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L147-L150

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
variable {A K : Type} [CommRing A] [CommRing K] {n : ℕ}
variable {f : A →+* K} {P : GL (Fin n) K} {a a' b b' : Matrix (Fin n) (Fin n) A}
variable {r t : ℕ}

theorem GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.newE_apply (P : GL (Fin n) K) (Q : GL (Fin r) K) (e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K)))
    (u : Fin n → K) : newE P Q e u =
      ((Q : Matrix (Fin r) (Fin r) K).mulVec (e (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec u)).1,
        (e (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec u)).2) := by sorry
