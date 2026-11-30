-- Prove2me | Theorems.hex_9f.hex_65.Thm_GlobalTheory_CompactHarm_omE_nn
-- name    : GlobalTheory.CompactHarm.omE_nn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:43.085361+00:00
-- url     : https://prove2.me/theorems/9f652256-b47c-59c5-9154-0ab207968d20
-- title:
--   Compact Harm: om E nn
-- statement:
--   The Compact Harm construction uses the om E nn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L23-L32

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem GlobalTheory.CompactHarm.omE_nn {p q r s : ℕ} (u v : Ln p q r s) (hu : linePos u = false) (hv : linePos v = false)
    (P : Pol p q r s) :
    omE u v P = -(X v * pderiv u P) - (if u = v then (1 / 2 : ℂ) else 0) • P := by sorry
