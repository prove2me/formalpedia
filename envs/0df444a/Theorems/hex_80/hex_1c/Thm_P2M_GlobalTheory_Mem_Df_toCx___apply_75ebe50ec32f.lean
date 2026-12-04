-- Prove2me | Theorems.hex_80.hex_1c.Thm_P2M_GlobalTheory_Mem_Df_toCx___apply_75ebe50ec32f
-- name    : P2M_GlobalTheory_Mem_Df_toCx___apply_75ebe50ec32f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:41.12549+00:00
-- url     : https://prove2.me/theorems/801cf5af-1eea-58a6-810d-560599861436
-- title:
--   P2 M Global Theory Mem Df to Cx   apply 75ebe50ec32f: P2 M Global Theory Mem Df to Cx   apply 75ebe50ec32f
-- statement:
--   The P2 M Global Theory Mem Df to Cx   apply 75ebe50ec32f construction uses the P2 M Global Theory Mem Df to Cx   apply 75ebe50ec32f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralFormsHermLatticeGoodAndComplexBasis.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralFormsHermLatticeGoodAndComplexBasis.lean#L29-L30

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df

theorem P2M_GlobalTheory_Mem_Df_toCx___apply_75ebe50ec32f {B : Base} {X : PreX B.toPre} (I : TC B X) (hX : B.fields.Ok) (a : I.ι) (x : (MtHL I hX a).V) :
    toCxₛₗ I hX a x = toCx I hX a x := by sorry

alias «GlobalTheory».«Mem».«Df».«toCxₛₗ_apply» := P2M_GlobalTheory_Mem_Df_toCx___apply_75ebe50ec32f
