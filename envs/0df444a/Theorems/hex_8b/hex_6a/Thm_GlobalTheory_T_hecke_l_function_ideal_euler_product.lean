-- Prove2me | Theorems.hex_8b.hex_6a.Thm_GlobalTheory_T_hecke_l_function_ideal_euler_product
-- name    : GlobalTheory.T.hecke_l_function_ideal_euler_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:28.456278+00:00
-- url     : https://prove2.me/theorems/8b6a7713-2bbc-545f-ace1-4cabc5858e86
-- title:
--   T: hecke l function ideal euler product
-- statement:
--   The T construction uses the hecke l function ideal euler product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_l_function_ideal_euler_product : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (T : Set (Pl F)) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → FractionalIdeal.count E w 𝔞 = 0) → ∀ s : ℂ, HasProd (fun v : {v : Pl F // v ∉ T} => ∏ w ∈ aboveF (L := E) F v.1, ((val ν w ^ FractionalIdeal.count E w 𝔞 : ℂˣ) : ℂ) * npow w (-(s * (FractionalIdeal.count E w 𝔞 : ℂ)))) (((idealVal ν 𝔞 : ℂˣ) : ℂ) * (nrm 𝔞 : ℂ) ^ (-s)) := by sorry
