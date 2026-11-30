-- Prove2me | Theorems.hex_b5.hex_a7.Thm_GlobalTheory_Mem_linearIndependent_semilinear_of_basis
-- name    : GlobalTheory.Mem.linearIndependent_semilinear_of_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:50:45.991701+00:00
-- url     : https://prove2.me/theorems/b5a7812a-e081-59cc-afa8-8735c92c1eaa
-- title:
--   Mem: linear Independent semilinear of basis
-- statement:
--   The Mem construction uses the linear Independent semilinear of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearIndependentSemilinearOfBasis.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearIndependentSemilinearOfBasis.lean#L17-L49

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexExtension
import Definitions.hex_f0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRestrictedFrames
import Definitions.hex_a7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemilinearBasisImageIndepOfBasis
import Definitions.hex_a1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentSemilinearOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain

theorem GlobalTheory.Mem.linearIndependent_semilinear_of_basis {K : Type} [Field K] (e : K →+* ℂ) {V : Type} [AddCommGroup V]
    [Module K V] {W : Type} [AddCommGroup W] [Module ℂ W] (j : V →ₛₗ[e] W) {ι κ : Type}
    (b : Module.Basis ι K V) (hb : LinearIndependent ℂ (fun i => j (b i))) (v : κ → V)
    (hv : LinearIndependent K v) : LinearIndependent ℂ (fun i => j (v i)) := by sorry
