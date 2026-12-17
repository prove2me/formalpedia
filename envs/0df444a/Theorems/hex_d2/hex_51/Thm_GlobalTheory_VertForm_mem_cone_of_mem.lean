-- Prove2me | Theorems.hex_d2.hex_51.Thm_GlobalTheory_VertForm_mem_cone_of_mem
-- name    : GlobalTheory.VertForm.mem_cone_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:42:17.031914+00:00
-- url     : https://prove2.me/theorems/d2512e92-fd76-5fca-b267-8f22c9252956
-- title:
--   Vert Form: mem cone of mem
-- statement:
--   The Vert Form construction uses the mem cone of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L49-L49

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
variable {num : Form E D} {G : Set E}

theorem GlobalTheory.VertForm.mem_cone_of_mem {x : E} (h : x ∈ G) : x ∈ cone num G := by sorry
