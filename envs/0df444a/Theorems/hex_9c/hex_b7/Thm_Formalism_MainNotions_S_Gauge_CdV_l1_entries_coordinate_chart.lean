-- Prove2me | Theorems.hex_9c.hex_b7.Thm_Formalism_MainNotions_S_Gauge_CdV_l1_entries_coordinate_chart
-- name    : Formalism.MainNotions.S.Gauge.CdV.l1_entries_coordinate_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:04.774078+00:00
-- url     : https://prove2.me/theorems/9cb7e729-df71-404d-b7d2-6edc8d827dfd
-- title:
--   Cd V: l1 entries coordinate chart
-- statement:
--   The Cd V construction uses the l1 entries coordinate chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfV.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfV.lean#L86-L89

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_9c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TraceMulConjTransposeReal
import Definitions.hex_9f.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge Formalism.MainNotions.S.Gauge.CdV
variable {n P Q : ℕ}
local notation "ι" => Fin P ⊕ Fin Q
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
variable (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)

theorem Formalism.MainNotions.S.Gauge.CdV.l1_entries_coordinate_chart (t : EL ε) :
    ∑ i, ∑ j, ‖((phiC ε e h1 h2 t : Formalism.BasicNotions.lieU P Q) : Matrix ι ι ℂ) i j‖ = ∑ a, ∑ b, ‖linT ε t a b‖ := by sorry
