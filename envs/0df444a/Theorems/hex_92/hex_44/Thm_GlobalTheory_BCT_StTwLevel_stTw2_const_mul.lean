-- Prove2me | Theorems.hex_92.hex_44.Thm_GlobalTheory_BCT_StTwLevel_stTw2_const_mul
-- name    : GlobalTheory.BCT.StTwLevel.stTw2_const_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:59:25.954387+00:00
-- url     : https://prove2.me/theorems/92440142-f796-584f-9342-04dd0cd808f0
-- title:
--   St Tw Level: st Tw2 const mul
-- statement:
--   The St Tw Level construction uses the st Tw2 const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalIntegralIntegralNormCongruen.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalIntegralIntegralNormCongruen.lean#L51-L54

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTwLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.StTwLevel.stTw2_const_mul (a b : ℕ) (w : Pl E) (Q₁ Q₂ : (w.adicCompletion E)[X]) (c : ℂ)
    (φ : GLw a w × GLw b w → ℂ) : stTw2 a b w Q₁ Q₂ (fun y => c * φ y) = c * stTw2 a b w Q₁ Q₂ φ := by sorry
