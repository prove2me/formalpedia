-- Prove2me | Theorems.hex_bf.hex_47.Thm_GlobalTheory_PolarU_Conj_kron_noMix
-- name    : GlobalTheory.PolarU.Conj.kron_noMix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:38:54.098834+00:00
-- url     : https://prove2.me/theorems/bf478c9a-befa-535a-9b8e-8e5713951b7c
-- title:
--   Conj: kron no Mix
-- statement:
--   The Conj construction uses the kron no Mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L67-L76

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}

theorem GlobalTheory.PolarU.Conj.kron_noMix {k l : Mat p q} (hk : IsKC k) (hl : IsKC l) (i j : Ix p q × Ix p q)
    (h : ¬ (sameBlock i.1 i.2 ↔ sameBlock j.1 j.2)) : (k ⊗ₖ lᵀ) i j = 0 := by sorry
