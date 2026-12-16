-- Prove2me | Theorems.hex_7e.hex_a1.Thm_GlobalTheory_TwU_mem_latBack
-- name    : GlobalTheory.TwU.mem_latBack
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:07:10.885915+00:00
-- url     : https://prove2.me/theorems/7ea1fecd-b061-5af7-84ba-f06e9dae7db3
-- title:
--   Tw U: mem lat Back
-- statement:
--   The Tw U construction uses the mem lat Back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemLatBack.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemLatBack.lean#L36-L37

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.TwU.mem_latBack {n : ℕ} (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (y : Sp X.E n) :
    y ∈ latBack s L ↔ (fun l => s.iE (y l)) ∈ L := by sorry
