-- Prove2me | Theorems.hex_6e.hex_b4.Thm_GlobalTheory_DistLa_rgt_add
-- name    : GlobalTheory.DistLa.rgt_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:54:32.618839+00:00
-- url     : https://prove2.me/theorems/6eb4a354-8c49-5afc-b12f-420cbca022a8
-- title:
--   Dist La: rgt add
-- statement:
--   The Dist La construction uses the rgt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeTriplesDistributive.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeTriplesDistributive.lean#L62-L67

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

theorem GlobalTheory.DistLa.rgt_add (P : Matrix (Fin N) (Fin N) D.host.E) (z : VC D N N') : rgt P z + rgt (1 - P) z = z := by sorry
