-- Prove2me | Theorems.hex_c1.hex_02.Thm_P2M_CompanionTheory_D_Inhab_TypeExists__R_apply_d4756ee39c9a
-- name    : P2M_CompanionTheory_D_Inhab_TypeExists__R_apply_d4756ee39c9a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:43.576993+00:00
-- url     : https://prove2.me/theorems/c102ea0c-d4ad-5df6-86e1-6c671fe4ac2b
-- title:
--   P2 M Companion Theory D Inhab Type Exists  R apply d4756ee39c9a: P2 M Companion Theory D Inhab Type Exists  R apply d4756ee39c9a
-- statement:
--   The P2 M Companion Theory D Inhab Type Exists  R apply d4756ee39c9a construction uses the P2 M Companion Theory D Inhab Type Exists  R apply d4756ee39c9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L78-L79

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

theorem P2M_CompanionTheory_D_Inhab_TypeExists__R_apply_d4756ee39c9a (g : Mx k r) (v : EuclideanSpace ℂ R.I) :
    πR R B g v = WithLp.toLp 2 (R.ρ (fm B g) *ᵥ v.ofLp) := by sorry

alias «CompanionTheory».«D».«Inhab».«TypeExists».«πR_apply» := P2M_CompanionTheory_D_Inhab_TypeExists__R_apply_d4756ee39c9a
