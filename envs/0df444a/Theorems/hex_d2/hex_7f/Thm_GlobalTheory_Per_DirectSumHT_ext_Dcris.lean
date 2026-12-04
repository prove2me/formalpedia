-- Prove2me | Theorems.hex_d2.hex_7f.Thm_GlobalTheory_Per_DirectSumHT_ext_Dcris
-- name    : GlobalTheory.Per.DirectSumHT.ext_Dcris
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:16.743297+00:00
-- url     : https://prove2.me/theorems/d27feb61-16ee-5e6c-9fd3-ab60e5fd7f05
-- title:
--   Direct Sum HT: ext Dcris
-- statement:
--   The Direct Sum HT construction uses the ext Dcris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L123-L131

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DirectSumHT
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}

theorem GlobalTheory.Per.DirectSumHT.ext_Dcris (f : V →ₗ[LL] V') (h : ∀ g v, f (ρ g v) = ρ' g (f v)) :
    ∀ x ∈ Dcris PD ρ, ext B f x ∈ Dcris PD ρ' := by sorry
