-- Prove2me | Theorems.hex_be.hex_36.Thm_GlobalTheory_Shin_HcAssoc_hcT_conj
-- name    : GlobalTheory.Shin.HcAssoc.hcT_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:24.766238+00:00
-- url     : https://prove2.me/theorems/be3651fc-1ad3-5599-9fad-8632c099bfd6
-- title:
--   Hc Assoc: hc T conj
-- statement:
--   The Hc Assoc construction uses the hc T conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L86-L96

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.hcT_conj [Fintype F] {a b n : ℕ} (hn : n = a + b) (Φ : GL (Fin a) F → GL (Fin b) F → ℂ)
    (h₁ : GL (Fin a) F) (h₂ : GL (Fin b) F) (x : GL (Fin n) F) :
    hcT a b (fun u v => Φ (h₁⁻¹ * u * h₁) (h₂⁻¹ * v * h₂)) n x = hcT a b Φ n x := by sorry
