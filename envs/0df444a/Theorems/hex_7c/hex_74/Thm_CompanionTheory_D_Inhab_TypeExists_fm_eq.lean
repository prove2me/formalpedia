-- Prove2me | Theorems.hex_7c.hex_74.Thm_CompanionTheory_D_Inhab_TypeExists_fm_eq
-- name    : CompanionTheory.D.Inhab.TypeExists.fm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:42.534255+00:00
-- url     : https://prove2.me/theorems/7c749d8a-538f-597d-a46e-c8e8769eab98
-- title:
--   Type Exists: fm eq
-- statement:
--   The Type Exists construction uses the fm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L18-L22

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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

theorem CompanionTheory.D.Inhab.TypeExists.fm_eq (B : Fin k → Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (a b : Fin k) :
    fm B g a b = ∑ p, ∑ q, (star (B a) ᵥ* Hpk k r) p * g p q * B b q := by sorry
