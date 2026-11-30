-- Prove2me | Theorems.hex_bf.hex_dc.Thm_Formalism_MainNotions_G_Joints_windows_at
-- name    : Formalism.MainNotions.G.Joints.windows_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:43.581473+00:00
-- url     : https://prove2.me/theorems/bfdcb83a-1a15-546f-b123-72e1fde69f26
-- title:
--   Joints: windows at
-- statement:
--   The Joints construction uses the windows at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L245-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L245-L296

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.windows_at {D : D7} (L : SizeData₂ D) (K : Consts) (hK : K.Nonneg) (hS : Formalism.MainNotions.SizesAt L)
    (hLa : La K L.sc = L.LaG) (hrho : rho D K L.sc ≤ 1 / 7) (hx : 24 ≤ L.sc.x) (p : ℕ) (t0 : HH D) :
    (∀ s ∈ topsPos D p t0, wPos D p t0 (aL L) s ∈ winA D L.sc ∧ wPos D p t0 (bL L) s ∈ winB D K L.sc) ∧
    (∀ s ∈ topsPos D p t0, (L.sc.a - cG L) + (⌊cG L⌋₊ : ℝ) ≤ (wPos D p t0 (aL L) s : ℝ) ∧
      (wPos D p t0 (aL L) s : ℝ) ≤ 2 * (L.sc.a - cG L) - (⌊cG L⌋₊ : ℝ) ∧
      (wPos D p t0 (bL L) s : ℝ) + 2 * (⌊cG L⌋₊ : ℝ) ≤ c0num L) := by sorry
