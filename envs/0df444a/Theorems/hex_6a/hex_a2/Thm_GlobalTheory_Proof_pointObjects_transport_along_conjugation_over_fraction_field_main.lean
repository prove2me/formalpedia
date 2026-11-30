-- Prove2me | Theorems.hex_6a.hex_a2.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_main
-- name    : GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:12:35.264274+00:00
-- url     : https://prove2.me/theorems/6aa2896f-43d9-5490-96e7-d3367bcb8213
-- title:
--   point Objects transport along conjugation over fraction field: main
-- statement:
--   The point Objects transport along conjugation over fraction field construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L210-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L210-L295

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
import Theorems.hex_04.hex_86.Thm_GlobalTheory_Proof_BlockDeterminant_main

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

theorem GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.main : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc) (r r' : (N.X i → (GE N →* GL (Fin R.nV) (N.O i)))) (ρ ρ' : (N.X i → (GE N →* GL (Fin R.r) (N.O i)))) (π : N.X i), (∀ x, (∃ Pm : GL (Fin R.nV) (KK N i), ∀ g, (Pm : Matrix (Fin R.nV) (Fin R.nV) (KK N i)) * (rO N i r x g).map (toK N i) = (rO N i r' x g).map (toK N i) * (Pm : Matrix (Fin R.nV) (Fin R.nV) (KK N i)))) → (∃ Pm : GL (Fin R.r) (KK N i), ∀ g, (Pm : Matrix (Fin R.r) (Fin R.r) (KK N i)) * (rhoO N i ρ π g).map (toK N i) = (rhoO N i ρ' π g).map (toK N i) * (Pm : Matrix (Fin R.r) (Fin R.r) (KK N i))) → ∀ S : IdempotentChoiceData N i, GoodCongruenceObjects N r ρ π S → ∃ S' : IdempotentChoiceData N i, S'.g0 = S.g0 ∧ GoodCongruenceObjects N r' ρ' π S' := by sorry
