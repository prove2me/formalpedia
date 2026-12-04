-- Prove2me | Theorems.hex_4b.hex_1f.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow__b421cc9a338e
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow__b421cc9a338e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:24.296145+00:00
-- url     : https://prove2.me/theorems/4b1f112f-8b18-5061-94e6-a3c3e3ba2965
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field finite Index range pow  b421cc9a338e: P2 M Reciprocity Theory Discrete Groups Local Class Field finite Index range pow  b421cc9a338e
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field finite Index range pow  b421cc9a338e construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field finite Index range pow  b421cc9a338e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L120-L125

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow__b421cc9a338e (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) :
    (powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«finiteIndex_range_pow'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow__b421cc9a338e
