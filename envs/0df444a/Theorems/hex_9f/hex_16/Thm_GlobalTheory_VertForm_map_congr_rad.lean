-- Prove2me | Theorems.hex_9f.hex_16.Thm_GlobalTheory_VertForm_map_congr_rad
-- name    : GlobalTheory.VertForm.map_congr_rad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:40:05.329696+00:00
-- url     : https://prove2.me/theorems/9f16cf25-2587-5e1c-ae13-d5eed8af0df9
-- title:
--   Vert Form: map congr rad
-- statement:
--   The Vert Form construction uses the map congr rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L34-L43

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.Mean4O
open scoped NNReal
open GlobalTheory GlobalTheory.VertForm
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : ℕ}

theorem GlobalTheory.VertForm.map_congr_rad (num : Form E D) {v w : Fin (D + 1) → E} (h : ∀ j, v j - w j ∈ rad num) : num v = num w := by sorry
