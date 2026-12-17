-- Prove2me | Theorems.hex_62.hex_5e.Thm_GlobalTheory_shortExact_pullback_cokernel_of_shortExact
-- name    : GlobalTheory.shortExact_pullback_cokernel_of_shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:18.736518+00:00
-- url     : https://prove2.me/theorems/625e876c-4d63-5847-a2d8-61ff3a48327e
-- title:
--   Global Theory: short Exact pullback cokernel of short Exact
-- statement:
--   The Global Theory construction uses the short Exact pullback cokernel of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactPullbackCompatibleSub.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactPullbackCompatibleSub.lean#L11-L50

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactPullbackCompatibleSub
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.shortExact_pullback_cokernel_of_shortExact {C : Type*} [Category C] [Abelian C]
    {A E₂ E₃ F F' : C} (b : E₂ ⟶ E₃) [Epi b] (ιF : F ⟶ E₃)
    (ι' : F' ⟶ E₃) [Mono ι'] (s : F ⟶ F') (hs : s ≫ ι' = ιF) (f : A ⟶ E₂)
    (hz : f ≫ b ≫ cokernel.π ιF = 0) (hS : (ShortComplex.mk f (b ≫ cokernel.π ιF) hz).ShortExact)
    (t : A ⟶ pullback b ι') (τ : A ⟶ F) (ht1 : t ≫ pullback.fst b ι' = f)
    (ht2 : t ≫ pullback.snd b ι' = τ ≫ s) :
    ∃ hz' : t ≫ pullback.snd b ι' ≫ cokernel.π s = 0,
      (ShortComplex.mk t (pullback.snd b ι' ≫ cokernel.π s) hz').ShortExact := by sorry
