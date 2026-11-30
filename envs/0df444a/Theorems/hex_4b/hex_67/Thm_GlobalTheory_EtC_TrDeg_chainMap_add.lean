-- Prove2me | Theorems.hex_4b.hex_67.Thm_GlobalTheory_EtC_TrDeg_chainMap_add
-- name    : GlobalTheory.EtC.TrDeg.chainMap_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:03.981747+00:00
-- url     : https://prove2.me/theorems/4b670102-d7d0-5e78-acc9-7af5ef1f40f7
-- title:
--   Tr Deg: chain Map add
-- statement:
--   The Tr Deg construction uses the chain Map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceOfFiniteEtaleDegree.lean#L24-L28

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChange
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrDeg
open GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.TrDeg.chainMap_add {X Y : Scheme.{0}} (t t' : freeSch R X ⟶ freeSch R Y) :
    chainMap R (t + t') = chainMap R t + chainMap R t' := by sorry
