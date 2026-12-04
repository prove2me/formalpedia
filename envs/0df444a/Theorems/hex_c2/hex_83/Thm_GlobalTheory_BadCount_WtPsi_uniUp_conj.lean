-- Prove2me | Theorems.hex_c2.hex_83.Thm_GlobalTheory_BadCount_WtPsi_uniUp_conj
-- name    : GlobalTheory.BadCount.WtPsi.uniUp_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:52.509266+00:00
-- url     : https://prove2.me/theorems/c283c1a1-b234-50fe-bf3b-fa4f03a3b32f
-- title:
--   Wt Psi: uni Up conj
-- statement:
--   The Wt Psi construction uses the uni Up conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightUpperUnitriangularIdempotentIndepCharacter.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightUpperUnitriangularIdempotentIndepCharacter.lean#L27-L33

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_86.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.WtPsi
open Formalism.L2.SG.Pf.AllRowsWt Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (c : ZMod g)

theorem GlobalTheory.BadCount.WtPsi.uniUp_conj (hc : c ≠ 0) (u : Matrix (Fin N) (Fin N) (ZMod g)) :
    IsUniUp (diagonal (fun i : Fin N => (tN 0 N c i)⁻¹) * u * diagonal (fun i : Fin N => tN 0 N c i)) ↔ IsUniUp u := by sorry
