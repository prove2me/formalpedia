-- Prove2me | Theorems.hex_99.hex_c6.Thm_GlobalTheory_MemLoc_SecUniq_sec_root
-- name    : GlobalTheory.MemLoc.SecUniq.sec_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:33.848968+00:00
-- url     : https://prove2.me/theorems/99c66cc3-7174-5552-a967-e6cf2f516f13
-- title:
--   Sec Uniq: sec root
-- statement:
--   The Sec Uniq construction uses the sec root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusSimpleRootsSectionUniqueEquivariant.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusSimpleRootsSectionUniqueEquivariant.lean#L53-L56

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecUniq
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.SecUniq.sec_root (o : Om l →+* Per.BdRp l) (ho : IsSec o) (x : Om l) (y : Per.BdRp l)
    (f : Polynomial (Om l)) (hy : Per.θD l y = (x : ℂ_[l])) (h0 : f.eval x = 0)
    (h1 : f.derivative.eval x ≠ 0) (h2 : (f.map o).eval y = 0) : y = o x := by sorry
