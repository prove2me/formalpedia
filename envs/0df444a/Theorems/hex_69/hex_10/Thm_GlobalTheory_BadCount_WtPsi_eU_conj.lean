-- Prove2me | Theorems.hex_69.hex_10.Thm_GlobalTheory_BadCount_WtPsi_eU_conj
-- name    : GlobalTheory.BadCount.WtPsi.eU_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:24:06.144359+00:00
-- url     : https://prove2.me/theorems/6910c1fd-cddf-5202-b5ca-2207fd88aa94
-- title:
--   Wt Psi: e U conj
-- statement:
--   The Wt Psi construction uses the e U conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightUpperUnitriangularIdempotentIndepCharacter.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightUpperUnitriangularIdempotentIndepCharacter.lean#L35-L66

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_86.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacter
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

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

theorem GlobalTheory.BadCount.WtPsi.eU_conj (hc : c ≠ 0) (ψ : AddChar (ZMod g) ℂ) :
    haveI : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
    MonoidAlgebra.single (T 0 N c hc) 1 * eU g N ψ * MonoidAlgebra.single (T 0 N c hc)⁻¹ 1 =
      eU g N (ψ.mulShift c) := by sorry
