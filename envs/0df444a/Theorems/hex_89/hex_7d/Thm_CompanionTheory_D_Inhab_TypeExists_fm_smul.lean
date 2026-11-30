-- Prove2me | Theorems.hex_89.hex_7d.Thm_CompanionTheory_D_Inhab_TypeExists_fm_smul
-- name    : CompanionTheory.D.Inhab.TypeExists.fm_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:53.004345+00:00
-- url     : https://prove2.me/theorems/897d8d54-d314-4eaf-8a6e-db3028bb95f3
-- title:
--   Type Exists: fm smul
-- statement:
--   The Type Exists construction uses the fm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L28-L30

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

theorem CompanionTheory.D.Inhab.TypeExists.fm_smul (B : Fin k → Fin (2 * r + k + 1) → ℂ) (c : ℂ) (g : Mx k r) : fm B (c • g) = c • fm B g := by sorry
