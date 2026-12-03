-- Prove2me | Theorems.hex_b8.hex_80.Thm_Formalism_MainNotions_N_KTate_finrank_H1fV_congr
-- name    : Formalism.MainNotions.N.KTate.finrank_H1fV_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:47:36.711167+00:00
-- url     : https://prove2.me/theorems/b8808530-5e24-5043-93fe-59149ccb4533
-- title:
--   KTate: finrank H1f V congr
-- statement:
--   The KTate construction uses the finrank H1f V congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemIntegralSpanIffImage.lean#L1064-L1094
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemIntegralSpanIffImage.lean#L1064-L1094

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ Kk : Type} [Field Qp] [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V W : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousConstSMul LL W]
    (ρ : Representation LL G V) (ρ' : Representation LL G W)

theorem Formalism.MainNotions.N.KTate.finrank_H1fV_congr (f : V ≃ₗ[LL] W) (hf : Continuous f) (hf' : Continuous f.symm)
    (heq : ∀ g v, f (ρ g v) = ρ' g (f v)) :
    Module.finrank LL (FiniteCohomology PD ρ) = Module.finrank LL (FiniteCohomology PD ρ') := by sorry
