-- Prove2me | Theorems.hex_60.hex_51.Thm_GlobalTheory_Mem_ValAlg_prod_rule_two
-- name    : GlobalTheory.Mem.ValAlg.prod_rule_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:33.603591+00:00
-- url     : https://prove2.me/theorems/60517977-7ff7-5b60-baf6-1eb4d7ca3f15
-- title:
--   Val Alg: prod rule two
-- statement:
--   The Val Alg construction uses the prod rule two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L38-L70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.ValAlg.prod_rule_two (χ : HChar L) (S : Finset (HeightOneSpectrum (𝓞 L))) (hS : ∀ v, v ∉ S → χ.UnrAt v)
    (v v' : HeightOneSpectrum (𝓞 L)) (hv : v ∉ S) (hv' : v' ∉ S) (j : ℕ) (a : 𝓞 L) (ha : a ≠ 0)
    (h : Ideal.span {a} = v.asIdeal * v'.asIdeal ^ j) :
    χ.inf (uOf a ha) * (∏ w ∈ S, χ.locK w (uOf a ha)) * (χ.val v * χ.val v' ^ j) = 1 := by sorry
