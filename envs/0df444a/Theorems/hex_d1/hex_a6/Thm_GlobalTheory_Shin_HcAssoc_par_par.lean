-- Prove2me | Theorems.hex_d1.hex_a6.Thm_GlobalTheory_Shin_HcAssoc_par_par
-- name    : GlobalTheory.Shin.HcAssoc.par_par
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:49.317631+00:00
-- url     : https://prove2.me/theorems/d1a6b80e-2b39-5d7d-a1ed-95b6e584976a
-- title:
--   Hc Assoc: par par
-- statement:
--   The Hc Assoc construction uses the par par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L171-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L171-L191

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

theorem GlobalTheory.Shin.HcAssoc.par_par {a b c n : ℕ} (hn : n = a + b + c) (M : Matrix (Fin n) (Fin n) F) :
    (InParM (a + b) M ∧ InParM a (tl (a + b) M)) ↔ (InParM a M ∧ InParM b (br a (b + c) M)) := by sorry
