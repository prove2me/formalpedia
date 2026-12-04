-- Prove2me | Theorems.hex_95.hex_d8.Thm_GlobalTheory_MemLoc_IsCrisP_on_ainf
-- name    : GlobalTheory.MemLoc.IsCrisP.on_ainf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:49.612169+00:00
-- url     : https://prove2.me/theorems/95d8e9fe-5dd3-5724-b3fc-c48de979f0d1
-- title:
--   Is Cris P: on ainf
-- statement:
--   The Is Cris P construction uses the on ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBcrisToBdR.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBcrisToBdR.lean#L11-L16

import Mathlib
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_15.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBcrisToBdR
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

theorem GlobalTheory.MemLoc.IsCrisP.on_ainf {l : ℕ} [Fact l.Prime] {j : Per.Acris l →+* Per.BdRp l} (hj : IsCrisP j)
    (a : Per.Ainf l) :
    j (algebraMap (Per.Ainf l) (Per.Acris l) a) =
      algebraMap (Per.AinfP l) (Per.BdRp l) (algebraMap (Per.Ainf l) (Per.AinfP l) a) := by sorry
