-- Prove2me | Theorems.hex_cd.hex_50.Thm_P2M_GlobalTheory_Reg_CellChart_adjoin_insert_eq__02925baf2d2c
-- name    : P2M_GlobalTheory_Reg_CellChart_adjoin_insert_eq__02925baf2d2c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:55:56.192948+00:00
-- url     : https://prove2.me/theorems/cd508ac7-058d-55e8-89cd-d8cb36289e2c
-- title:
--   P2 M Global Theory Reg Cell Chart adjoin insert eq  02925baf2d2c: P2 M Global Theory Reg Cell Chart adjoin insert eq  02925baf2d2c
-- statement:
--   The P2 M Global Theory Reg Cell Chart adjoin insert eq  02925baf2d2c construction uses the P2 M Global Theory Reg Cell Chart adjoin insert eq  02925baf2d2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L11-L38

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart

theorem P2M_GlobalTheory_Reg_CellChart_adjoin_insert_eq__02925baf2d2c {K O A F Ω : Type} [Field K] [CommRing O] [Algebra O K] [CommRing A] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] (i : A →+* F) (a₀ : A) (gens X : Set Ω)
    (h1 : ∀ a, algebraMap F Ω (i a) ∈ Subring.closure (Set.range ((algebraMap K Ω).comp (algebraMap O K)) ∪ gens))
    (h2 : X ⊆ gens)
    (h3 : gens ⊆ Algebra.adjoin K (algebraMap F Ω '' (Algebra.adjoin K (insert (i a₀)⁻¹ (Set.range i)) : Set F) ∪ X)) :
    Algebra.adjoin K (insert (algebraMap F Ω (i a₀))⁻¹ gens) =
      Algebra.adjoin K (algebraMap F Ω '' (Algebra.adjoin K (insert (i a₀)⁻¹ (Set.range i)) : Set F) ∪ X) := by sorry

alias «GlobalTheory».«Reg».«CellChart».«adjoin_insert_eq'» := P2M_GlobalTheory_Reg_CellChart_adjoin_insert_eq__02925baf2d2c
