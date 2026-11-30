-- Prove2me | Theorems.hex_a5.hex_83.Thm_GlobalTheory_Ex_TorsDesc_s_mem_of_basis
-- name    : GlobalTheory.Ex.TorsDesc.s_mem_of_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:08:16.734487+00:00
-- url     : https://prove2.me/theorems/a5839eb5-3fbd-5cc9-af9f-46337162ea03
-- title:
--   Tors Desc: s mem of basis
-- statement:
--   The Tors Desc construction uses the s mem of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionClassesDescendFiniteAlgebra.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionClassesDescendFiniteAlgebra.lean#L9-L23

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_21.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescentSubring
import Definitions.hex_aa.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionClassesDescendFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.TorsDesc

theorem GlobalTheory.Ex.TorsDesc.s_mem_of_basis {F : Type} [CommRing F] (N : NumD F) (U : Subgroup Fˣ) (g : N.Gt) {ι : Type}
    (e : Module.Basis ι ℤ N.X) (hθ : ∀ χ χ', N.θ (N.c χ) (N.c χ') g.b ∈ U) (he : ∀ l, g.s (e l) ∈ U) (χ : N.X) :
    g.s χ ∈ U := by sorry
