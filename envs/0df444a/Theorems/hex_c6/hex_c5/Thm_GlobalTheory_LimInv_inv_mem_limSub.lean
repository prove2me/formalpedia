-- Prove2me | Theorems.hex_c6.hex_c5.Thm_GlobalTheory_LimInv_inv_mem_limSub
-- name    : GlobalTheory.LimInv.inv_mem_limSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:12.714081+00:00
-- url     : https://prove2.me/theorems/c6c5db91-5921-5a48-b744-c23ad499709b
-- title:
--   Lim Inv: inv mem lim Sub
-- statement:
--   The Lim Inv construction uses the inv mem lim Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitEntriesMatrixInverseClosedProof.lean#L29-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitEntriesMatrixInverseClosedProof.lean#L29-L70

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitEntriesMatrixInverseClosedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
open GlobalTheory GlobalTheory.LimInv
variable {R V : Type} [CommRing R] [CommRing V]

theorem GlobalTheory.LimInv.inv_mem_limSub [IsDedekindDomain R] [IsDomain V] [IsDiscreteValuationRing V]
    (φ : R →+* V) (q : R) (hq0 : φ q ≠ 0) (hqu : ¬ IsUnit (φ q)) (u : Vˣ)
    (hu : (u : V) ∈ limSub φ q) : ((u⁻¹ : Vˣ) : V) ∈ limSub φ q := by sorry
