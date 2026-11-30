-- Prove2me | Theorems.hex_52.hex_f3.Thm_GlobalTheory_Mem_Col2_normOneIdeleToFinerDeterminantClass_eq_mk
-- name    : GlobalTheory.Mem.Col2.normOneIdeleToFinerDeterminantClass_eq_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:58:26.806203+00:00
-- url     : https://prove2.me/theorems/52f3fc17-153d-5708-b583-5cc4538b564b
-- title:
--   Col2: norm One Idele To Finer Determinant Class eq mk
-- statement:
--   The Col2 construction uses the norm One Idele To Finer Determinant Class eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90USurjective.lean#L317-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90USurjective.lean#L317-L320

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLawsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open Formalism.L2.DIV Formalism.UG
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
variable (σ : H.E →ₐ[H.F] H.E) (hσ : ∀ x, σ x = H.conj x) (ι : AfE H.F H.E ≃+* FiniteAdeleRing (𝓞 H.E) H.E)
  (h1 : ∀ x : H.E, ι (x ⊗ₜ[H.F] 1) = algebraMap H.E _ x)
  (h2 : ∀ z, z ∈ RInt H.F H.E ↔ ∀ Q : HeightOneSpectrum (𝓞 H.E), Valued.v (ι z Q) ≤ 1)

theorem GlobalTheory.Mem.Col2.normOneIdeleToFinerDeterminantClass_eq_mk (x : (AfE H.F H.E)ˣ) (h : h90 σ x ∈ U1 σ) (a : Ideles H.E)
    (ha : (a : AdeleRing (𝓞 H.E) H.E).2 = ι (x : AfE H.F H.E)) :
    normOneIdeleToFinerDeterminantClass H SQ σ hσ ι h1 h2 ⟨_, h⟩ = QuotientGroup.mk a := by sorry
