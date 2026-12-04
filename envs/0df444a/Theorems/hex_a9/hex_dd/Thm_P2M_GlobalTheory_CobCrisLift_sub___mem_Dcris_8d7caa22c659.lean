-- Prove2me | Theorems.hex_a9.hex_dd.Thm_P2M_GlobalTheory_CobCrisLift_sub___mem_Dcris_8d7caa22c659
-- name    : P2M_GlobalTheory_CobCrisLift_sub___mem_Dcris_8d7caa22c659
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:35:15.754331+00:00
-- url     : https://prove2.me/theorems/a9ddce69-02af-54d3-85e8-6cee6fb69d47
-- title:
--   P2 M Global Theory Cob Cris Lift sub   mem Dcris 8d7caa22c659: P2 M Global Theory Cob Cris Lift sub   mem Dcris 8d7caa22c659
-- statement:
--   The P2 M Global Theory Cob Cris Lift sub   mem Dcris 8d7caa22c659 construction uses the P2 M Global Theory Cob Cris Lift sub   mem Dcris 8d7caa22c659 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCoboundaryLift.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCoboundaryLift.lean#L64-L72

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTateFilQuot
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.CobCrisLift
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_GlobalTheory_CobCrisLift_sub___mem_Dcris_8d7caa22c659 (c : G → V) (x : V ⊗[Qp] B)
    (hx : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) :
    x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ := by sorry

alias «GlobalTheory».«CobCrisLift».«sub_φ_mem_Dcris» := P2M_GlobalTheory_CobCrisLift_sub___mem_Dcris_8d7caa22c659
