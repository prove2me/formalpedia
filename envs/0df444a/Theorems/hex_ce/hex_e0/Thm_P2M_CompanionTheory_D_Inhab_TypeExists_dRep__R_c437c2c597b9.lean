-- Prove2me | Theorems.hex_ce.hex_e0.Thm_P2M_CompanionTheory_D_Inhab_TypeExists_dRep__R_c437c2c597b9
-- name    : P2M_CompanionTheory_D_Inhab_TypeExists_dRep__R_c437c2c597b9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:55:00.510072+00:00
-- url     : https://prove2.me/theorems/cee03a37-a378-5028-af96-02c4421a952a
-- title:
--   P2 M Companion Theory D Inhab Type Exists d Rep  R c437c2c597b9: P2 M Companion Theory D Inhab Type Exists d Rep  R c437c2c597b9
-- statement:
--   The P2 M Companion Theory D Inhab Type Exists d Rep  R c437c2c597b9 construction uses the P2 M Companion Theory D Inhab Type Exists d Rep  R c437c2c597b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L107-L115

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}
variable {ν : Fin k → ℤ} (R : HWRep k ν)

theorem P2M_CompanionTheory_D_Inhab_TypeExists_dRep__R_c437c2c597b9 (hB : IsFrameOf k r [z] B) (X : Mx k r) (v : EuclideanSpace ℂ R.I) :
    dRep (πR R B) X v = WithLp.toLp 2 (R.D (fm B X) *ᵥ v.ofLp) := by sorry

alias «CompanionTheory».«D».«Inhab».«TypeExists».«dRep_πR» := P2M_CompanionTheory_D_Inhab_TypeExists_dRep__R_c437c2c597b9
