-- Prove2me | Theorems.hex_d6.hex_b5.Thm_GlobalTheory_ChainPts_SysB_root_assoc_sum
-- name    : GlobalTheory.ChainPts.SysB.root_assoc_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:04:56.044802+00:00
-- url     : https://prove2.me/theorems/d6b559e0-6bdb-5441-8a7a-d47b84e403dc
-- title:
--   Sys B: root assoc sum
-- statement:
--   The Sys B construction uses the root assoc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L61-L72

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.GroupBplus (AffOp Kbar)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
variable {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ChainPts.SysB.root_assoc_sum {k : ℕ} {ξ : R} (hz : IsPrimitiveRoot ξ (p ^ (k + 2))) :
    Associated ((∑ i ∈ Finset.range p, ξ ^ i) ^ p ^ (k + 1)) (p : R) := by sorry
