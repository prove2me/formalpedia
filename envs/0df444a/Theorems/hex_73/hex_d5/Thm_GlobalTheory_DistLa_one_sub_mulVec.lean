-- Prove2me | Theorems.hex_73.hex_d5.Thm_GlobalTheory_DistLa_one_sub_mulVec
-- name    : GlobalTheory.DistLa.one_sub_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:54:59.138136+00:00
-- url     : https://prove2.me/theorems/73d55c17-e609-5c1a-9c42-b8cec3cbd871
-- title:
--   Dist La: one sub mul Vec
-- statement:
--   The Dist La construction uses the one sub mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeTriplesDistributive.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeTriplesDistributive.lean#L99-L101

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_64.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixProjectionSelfDualLatticesStatement
import Definitions.hex_46.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeTriplesDistributive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.DistLa
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.DistLa.one_sub_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) D.host.E) (v : Fin n → D.host.E) :
    (1 - P).mulVec v = v - P.mulVec v := by sorry
