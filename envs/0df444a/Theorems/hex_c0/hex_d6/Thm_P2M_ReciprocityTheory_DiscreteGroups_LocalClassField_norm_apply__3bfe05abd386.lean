-- Prove2me | Theorems.hex_c0.hex_d6.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_apply__3bfe05abd386
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_apply__3bfe05abd386
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:14:52.343445+00:00
-- url     : https://prove2.me/theorems/c0d64715-7a70-5bd6-86b9-ccdb6f94e391
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field norm apply  3bfe05abd386: P2 M Reciprocity Theory Discrete Groups Local Class Field norm apply  3bfe05abd386
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field norm apply  3bfe05abd386 construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field norm apply  3bfe05abd386 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsCT.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsCT.lean#L35-L36

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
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
variable {R : Type} [CommRing R] {C : Type} [Group C] [Fintype C] [TopologicalSpace C] [IsTopologicalGroup C] [DiscreteTopology C]

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_apply__3bfe05abd386 (M : TRep R C) (u : M.V) : M.rho.norm u = ∑ c, M.rho c u := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«norm_apply'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_apply__3bfe05abd386
