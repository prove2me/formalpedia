-- Prove2me | Theorems.hex_67.hex_8b.Thm_GlobalTheory_Shin_HcAssoc_hcT_smul
-- name    : GlobalTheory.Shin.HcAssoc.hcT_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:32.058745+00:00
-- url     : https://prove2.me/theorems/678b53ad-62ea-470b-891c-f863c0b57375
-- title:
--   Hc Assoc: hc T smul
-- statement:
--   The Hc Assoc construction uses the hc T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L105-L110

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

theorem GlobalTheory.Shin.HcAssoc.hcT_smul [Fintype F] {a b n : ℕ} (k : ℂ) (Φ : GL (Fin a) F → GL (Fin b) F → ℂ) (x : GL (Fin n) F) :
    hcT a b (fun u v => k * Φ u v) n x = k * hcT a b Φ n x := by sorry
