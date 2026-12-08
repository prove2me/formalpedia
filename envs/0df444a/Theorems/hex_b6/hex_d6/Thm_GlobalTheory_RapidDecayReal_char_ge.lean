-- Prove2me | Theorems.hex_b6.hex_d6.Thm_GlobalTheory_RapidDecayReal_char_ge
-- name    : GlobalTheory.RapidDecayReal.char_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:25:57.045882+00:00
-- url     : https://prove2.me/theorems/b6d653a2-4001-55e9-b578-34adf42608f2
-- title:
--   Rapid Decay Real: char ge
-- statement:
--   The Rapid Decay Real construction uses the char ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RapidDecaySmallestRatioAbsorbsHeightAndCharacter.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RapidDecaySmallestRatioAbsorbsHeightAndCharacter.lean#L22-L46

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeCoordinateLePowOfProdEqOneStatement
import Definitions.hex_08.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RapidDecaySmallestRatioAbsorbsHeightAndCharacter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.RapidDecayReal

theorem GlobalTheory.RapidDecayReal.char_ge (a : ℕ) (lam : Fin a → ℝ) (L : ℕ) (hL : ∑ i, |lam i| ≤ L) (r : Fin a → ℝ)
    (hr : ∀ i, 0 < r i) (K : ℝ) (hK : 1 ≤ K) (hb : ∀ i, r i ≤ K ∧ (r i)⁻¹ ≤ K) :
    (K ^ L)⁻¹ ≤ ∏ i, r i ^ lam i := by sorry
