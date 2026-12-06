-- Prove2me | Theorems.hex_95.hex_e1.Thm_GlobalTheory_TraceSelfDualAt_latLoc_le_of_smul_mem
-- name    : GlobalTheory.TraceSelfDualAt.latLoc_le_of_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:39.855124+00:00
-- url     : https://prove2.me/theorems/95e1fd53-9828-5431-b5a8-2d78de6058af
-- title:
--   Trace Self Dual At: lat Loc le of smul mem
-- statement:
--   The Trace Self Dual At construction uses the lat Loc le of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLatticeLocalisedByDifferent.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLatticeLocalisedByDifferent.lean#L21-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeLocalisedByDifferent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.TraceSelfDualAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.TraceSelfDualAt.latLoc_le_of_smul_mem {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (s : 𝓞 F) (hs : s ∉ v.asIdeal)
    (L L' : Submodule (𝓞 E) (Fin n → E)) (h : ∀ y ∈ L, algebraMap F E (s : F) • y ∈ L') :
    latLoc F L v ≤ latLoc F L' v := by sorry
