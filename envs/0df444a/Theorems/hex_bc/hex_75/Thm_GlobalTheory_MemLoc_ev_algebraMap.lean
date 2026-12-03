-- Prove2me | Theorems.hex_bc.hex_75.Thm_GlobalTheory_MemLoc_ev_algebraMap
-- name    : GlobalTheory.MemLoc.ev_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:26.039151+00:00
-- url     : https://prove2.me/theorems/bc753a6e-6883-577b-bcf7-a4fa79a32a77
-- title:
--   Mem Loc: ev algebra Map
-- statement:
--   The Mem Loc construction uses the ev algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFiltrationApproxByEnvelopeKernelPower.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFiltrationApproxByEnvelopeKernelPower.lean#L26-L28

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_a5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFiltrationApproxByEnvelopeKernelPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.ev_algebraMap (l : ℕ) [Fact l.Prime] (n : ℕ) (a : Per.AinfP l) :
    Per.ev l n (algebraMap (Per.AinfP l) (Per.BdRp l) a) = Ideal.Quotient.mk _ a := by sorry
