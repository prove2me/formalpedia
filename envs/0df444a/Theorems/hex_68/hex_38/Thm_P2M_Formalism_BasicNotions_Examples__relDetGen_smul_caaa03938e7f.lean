-- Prove2me | Theorems.hex_68.hex_38.Thm_P2M_Formalism_BasicNotions_Examples__relDetGen_smul_caaa03938e7f
-- name    : P2M_Formalism_BasicNotions_Examples__relDetGen_smul_caaa03938e7f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:42.05344+00:00
-- url     : https://prove2.me/theorems/6838c49b-a874-5e00-b6dc-70c58bcb419e
-- title:
--   P2 M Formalism Basic Notions Examples  rel Det Gen smul caaa03938e7f: P2 M Formalism Basic Notions Examples  rel Det Gen smul caaa03938e7f
-- statement:
--   The P2 M Formalism Basic Notions Examples  rel Det Gen smul caaa03938e7f construction uses the P2 M Formalism Basic Notions Examples  rel Det Gen smul caaa03938e7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L108-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L108-L138

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Tau : Type} [Fintype Tau] (emb : Tau → (E →+* ℂ))

theorem P2M_Formalism_BasicNotions_Examples__relDetGen_smul_caaa03938e7f (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (hmu : ∀ x : E, (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → ∏ τ : Tau, emb τ x = 1)
    (N : ℕ) (L L' : SDLat E N) (γ : Matrix.unitaryGroup (Fin N) E)
    (h : L'.1 = SDLat.smulLat (γ : Matrix (Fin N) (Fin N) E) L.1) :
    relDetGen emb N L L' = inverseEmbeddingProduct emb ⟨(γ : Matrix (Fin N) (Fin N) E).det, Matrix.det_of_mem_unitary γ.2⟩ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«relDetGen_smul» := P2M_Formalism_BasicNotions_Examples__relDetGen_smul_caaa03938e7f
