-- Prove2me | Theorems.hex_a4.hex_de.Thm_Formalism_MainNotions_Inhab_instW_fill
-- name    : Formalism.MainNotions.Inhab.instW_fill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:05.593585+00:00
-- url     : https://prove2.me/theorems/a4de0879-5098-5315-8030-7113b66f1481
-- title:
--   Inhab: inst W fill
-- statement:
--   The Inhab construction uses the inst W fill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L463-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L463-L470

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
variable {D} (L : SizeData₂ D)

theorem Formalism.MainNotions.Inhab.instW_fill (kapI : ℕ → (n' : ℕ) → Finset (Fin n') → (Fin n' → ℤ) → (Fin n' → ℤ) → ℝ) (ep : ℕ → ℕ) :
    ∀ j ∈ SizeData₂.lifts D, ∀ (τ : D.what₂.Tau) (z : Bool × G.HH D), (D.eTau τ : D.R.GG) = G.plGG D z →
      G.fill (instW L kapI ep) (G.bL L) j z = wj D j τ := by sorry
