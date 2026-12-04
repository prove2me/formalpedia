-- Prove2me | Theorems.hex_63.hex_73.Thm_GlobalTheory_SteepMult_AdPCasimir_adP_Eab_eq
-- name    : GlobalTheory.SteepMult.AdPCasimir.adP_Eab_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:25:00.359958+00:00
-- url     : https://prove2.me/theorems/6373cf74-a6f3-5925-8762-300526a4f2bf
-- title:
--   Ad PCasimir: ad P Eab eq
-- statement:
--   The Ad PCasimir construction uses the ad P Eab eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L9-L19

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.AdPCasimir.adP_Eab_eq (a b : Ix R S) (y z : NC R S) :
    adP (Eab b a) y z = (if y.1 = (b, z.1.2) then (if a = z.1.1 then 1 else 0) else 0)
      - (if y.1 = (z.1.1, a) then (if b = z.1.2 then 1 else 0) else 0) := by sorry
