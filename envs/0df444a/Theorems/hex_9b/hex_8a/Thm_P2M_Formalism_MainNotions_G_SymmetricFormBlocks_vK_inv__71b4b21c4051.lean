-- Prove2me | Theorems.hex_9b.hex_8a.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vK_inv__71b4b21c4051
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vK_inv__71b4b21c4051
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:18.790364+00:00
-- url     : https://prove2.me/theorems/9b8a88be-97d6-4b32-adb8-fc7d1b806227
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks v K inv  71b4b21c4051: P2 M Formalism Main Notions G Symmetric Form Blocks v K inv  71b4b21c4051
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks v K inv  71b4b21c4051 construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks v K inv  71b4b21c4051 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockBoundOfDualFamilies.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockBoundOfDualFamilies.lean#L29-L39

import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vK_inv__71b4b21c4051 {x : KK O} (hx0 : x ≠ 0) {q : ℚ} (hx : vK p x = (q : WithTop ℚ)) :
    vK p x⁻¹ = ((-q : ℚ) : WithTop ℚ) := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«vK_inv'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vK_inv__71b4b21c4051
