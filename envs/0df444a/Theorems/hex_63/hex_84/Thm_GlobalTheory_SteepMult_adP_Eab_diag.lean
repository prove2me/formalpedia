-- Prove2me | Theorems.hex_63.hex_84.Thm_GlobalTheory_SteepMult_adP_Eab_diag
-- name    : GlobalTheory.SteepMult.adP_Eab_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:20:28.922033+00:00
-- url     : https://prove2.me/theorems/6384dc1e-7a59-5596-a5b0-3d9ce78b0849
-- title:
--   Steep Mult: ad P Eab diag
-- statement:
--   The Steep Mult construction uses the ad P Eab diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightTensorRootShift.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightTensorRootShift.lean#L9-L15

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_55.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult

theorem GlobalTheory.SteepMult.adP_Eab_diag {R S : ℕ} (c : Ix R S) (y x : NC R S) :
    adP (Eab c c) y x =
      if y = x then ((if c = y.1.1 then 1 else 0) - (if c = y.1.2 then 1 else 0)) else 0 := by sorry
