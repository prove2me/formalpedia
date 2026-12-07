-- Prove2me | Theorems.hex_b0.hex_3a.Thm_GlobalTheory_LagrIntg_pureA_comp_mem
-- name    : GlobalTheory.LagrIntg.pureA_comp_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:39.869803+00:00
-- url     : https://prove2.me/theorems/b03a5627-fa57-56e1-a7bd-03813c7c216d
-- title:
--   Lagr Intg: pure A comp mem
-- statement:
--   The Lagr Intg construction uses the pure A comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeSumIntegrable.lean#L122-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeSumIntegrable.lean#L122-L147

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeSumIntegrable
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
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.LagrIntg
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable (F)

theorem GlobalTheory.LagrIntg.pureA_comp_mem {κ : Type} [Fintype κ] {r : ℕ} (a p : Fin r → κ → F)
    (hp : ∀ i j, ∑ k, p i k * a j k = if i = j then 1 else 0)
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    (fun x : Fin r → AF F => pureA F f g (linC (fun j k => algebraMap F (AF F) (a j k)) x)) ∈ schA F (Fin r) := by sorry
