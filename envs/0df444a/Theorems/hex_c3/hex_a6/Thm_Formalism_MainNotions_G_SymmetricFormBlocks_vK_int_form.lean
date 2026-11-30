-- Prove2me | Theorems.hex_c3.hex_a6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_vK_int_form
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.vK_int_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:45.891779+00:00
-- url     : https://prove2.me/theorems/c3a6055e-1a1b-5f22-9769-cb316c1a94ed
-- title:
--   Symmetric Form Blocks: v K int form
-- statement:
--   The Symmetric Form Blocks construction uses the v K int form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L23-L26

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.vK_int_form (x : KK O) (hx : x ≠ 0) : ∃ k : ℤ, vK p x = (((k : ℚ) / (ramE p O : ℚ) : ℚ) : WithTop ℚ) := by sorry
