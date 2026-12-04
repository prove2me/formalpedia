-- Prove2me | Theorems.hex_ae.hex_6b.Thm_GlobalTheory_Orb_exists_unitary_conj_of_complete
-- name    : GlobalTheory.Orb.exists_unitary_conj_of_complete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:45:33.18525+00:00
-- url     : https://prove2.me/theorems/ae6b7e77-1566-50e0-b976-1df2112a2620
-- title:
--   Orb: exists unitary conj of complete
-- statement:
--   The Orb construction uses the exists unitary conj of complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCyclicOfFiniteQuotient.lean#L46-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCyclicOfFiniteQuotient.lean#L46-L137

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {O : Type} [CommRing O] {r : ℕ}

theorem GlobalTheory.Orb.exists_unitary_conj_of_complete {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] [Finite (R ⧸ I)] [Algebra R O] [Module.Finite R O] {σ : O →+* O}
    (hk : ∀ c, σ (algebraMap R O c) = algebraMap R O c) (hσ : ∀ a, σ (σ a) = a) (hω : ∃ ω, IsUnit (ω - σ ω))
    {J : Matrix (Fin r) (Fin r) O} (hJ : IsHerm σ J) (hd : IsUnit J.det) {g h : Matrix (Fin r) (Fin r) O}
    (hg : cT σ g * J * g = J) (hh : cT σ h * J * h = J) (hs : IsRegSS g) (e : h.charpoly = g.charpoly) :
    ∃ u : GL (Fin r) O, cT σ u.1 * J * u.1 = J ∧ g * u = u * h := by sorry
