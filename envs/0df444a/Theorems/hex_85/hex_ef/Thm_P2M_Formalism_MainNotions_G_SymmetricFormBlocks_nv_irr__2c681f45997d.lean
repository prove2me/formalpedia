-- Prove2me | Theorems.hex_85.hex_ef.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_nv_irr__2c681f45997d
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_nv_irr__2c681f45997d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:04:38.564355+00:00
-- url     : https://prove2.me/theorems/85efdd19-3736-50ec-a3cf-d6d9e426c496
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks nv irr  2c681f45997d: P2 M Formalism Main Notions G Symmetric Form Blocks nv irr  2c681f45997d
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks nv irr  2c681f45997d construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks nv irr  2c681f45997d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L20-L21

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

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_nv_irr__2c681f45997d {w : O} (hw : Irreducible w) : dvrOrderNat w = 1 := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«nv_irr'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_nv_irr__2c681f45997d
