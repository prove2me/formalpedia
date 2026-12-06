-- Prove2me | Theorems.hex_d4.hex_2f.Thm_GlobalTheory_KapOrb_conj_mem_congSet_iff
-- name    : GlobalTheory.KapOrb.conj_mem_congSet_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:02:25.787324+00:00
-- url     : https://prove2.me/theorems/d42f2976-6b45-5974-a922-dc358c07d59b
-- title:
--   Kap Orb: conj mem cong Set iff
-- statement:
--   The Kap Orb construction uses the conj mem cong Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemPrincipalCongruenceSubgroupIff.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemPrincipalCongruenceSubgroupIff.lean#L47-L59

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemPrincipalCongruenceSubgroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb

theorem GlobalTheory.KapOrb.conj_mem_congSet_iff : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (n m : ℕ)
    (h k : GLw n w), k ∈ GlobalTheory.LFun.KGL w n → (k⁻¹ * h * k ∈ congSet w n m ↔ h ∈ congSet w n m) := by sorry
