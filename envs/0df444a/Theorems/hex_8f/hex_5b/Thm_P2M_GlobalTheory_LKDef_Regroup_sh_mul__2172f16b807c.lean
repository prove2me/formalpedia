-- Prove2me | Theorems.hex_8f.hex_5b.Thm_P2M_GlobalTheory_LKDef_Regroup_sh_mul__2172f16b807c
-- name    : P2M_GlobalTheory_LKDef_Regroup_sh_mul__2172f16b807c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:35.361879+00:00
-- url     : https://prove2.me/theorems/8f5b2724-3ffc-58af-b05b-32c9ed19fb5f
-- title:
--   P2 M Global Theory LKDef Regroup sh mul  2172f16b807c: P2 M Global Theory LKDef Regroup sh mul  2172f16b807c
-- statement:
--   The P2 M Global Theory LKDef Regroup sh mul  2172f16b807c construction uses the P2 M Global Theory LKDef Regroup sh mul  2172f16b807c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L15-L16

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem P2M_GlobalTheory_LKDef_Regroup_sh_mul__2172f16b807c (a b : G.C) : sh G (a * b) = sh G b * sh G a := by sorry

alias «GlobalTheory».«LKDef».«Regroup».«sh_mul'» := P2M_GlobalTheory_LKDef_Regroup_sh_mul__2172f16b807c
