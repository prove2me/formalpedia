-- Prove2me | Theorems.hex_70.hex_53.Thm_GlobalTheory_LagrIntg_exists_schwartz_comp
-- name    : GlobalTheory.LagrIntg.exists_schwartz_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:54.334037+00:00
-- url     : https://prove2.me/theorems/70530ee2-b615-5960-92ea-7a1f1724cef1
-- title:
--   Lagr Intg: exists schwartz comp
-- statement:
--   The Lagr Intg construction uses the exists schwartz comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeSumIntegrable.lean#L98-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeSumIntegrable.lean#L98-L118

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeSumIntegrable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.LagrIntg
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable (F)

theorem GlobalTheory.LagrIntg.exists_schwartz_comp {κ : Type} [Fintype κ] {r : ℕ} (c d : Fin r → κ → mixedEmbedding.mixedSpace F)
    (hdc : ∀ y, linD d (linC c y) = y) (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) :
    ∃ f' : SchwartzMap (Fin r → mixedEmbedding.mixedSpace F) ℂ, ∀ y, f' y = f (linC c y) := by sorry
