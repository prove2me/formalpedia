-- Prove2me | Theorems.hex_a9.hex_bc.Thm_GlobalTheory_CM_LieSpanBaseChange_exists_genFib_baseChange
-- name    : GlobalTheory.CM.LieSpanBaseChange.exists_genFib_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:20.196791+00:00
-- url     : https://prove2.me/theorems/a9bc49bb-6b40-5c66-92e9-a9400a8de35e
-- title:
--   Lie Span Base Change: exists gen Fib base Change
-- statement:
--   The Lie Span Base Change construction uses the exists gen Fib base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenLatticeImageLeSpanAfterBaseChange.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenLatticeImageLeSpanAfterBaseChange.lean#L22-L52

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_9c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenLatticeImageLeSpanAfterBaseChange
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieSpanBaseChange
open GlobalTheory.CM.LieBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {j : K →+* K'}

theorem GlobalTheory.CM.LieSpanBaseChange.exists_genFib_baseChange (T : PAT H (Sp (𝓞 K))) (T' : PAT H (Sp (𝓞 K')))
    (m : SABMap T'.t T.t (spMap (RingOfIntegers.mapRingHom j))) (F : GenFib T.pol) :
    ∃ (Q : Out.PolAV (Sp K')) (hd : SmoothOfRelativeDimension F.P₀.g Q.A.hom) (φ' : Q.A.left ⟶ T'.t.G.left)
      (fib : IsPolFibre (algebraMap (𝓞 K') K') T'.pol (withDim Q F.P₀.g hd) φ')
      (v' : Fin F.P₀.g → (epsR K' ⟶ Q.A)) (basis : IsLieBasis v'),
      (∀ τ : 𝓞 E →+* 𝓞 K, (GenFib.mk (withDim Q F.P₀.g hd) φ' fib v' basis : GenFib T'.pol).eigLat T'.t.act
          ((RingOfIntegers.mapRingHom j).comp τ) =
        Submodule.span (𝓞 K') ((fun c i => j (c i)) '' (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K)))) ∧
      ∀ (u : epsR (𝓞 K) ⟶ T.t.G) (c : Fin F.P₀.g → K), F.IsCoord u c → ∀ u' : epsR (𝓞 K') ⟶ T'.t.G,
        IsVecOver (RingOfIntegers.mapRingHom j) m.φ u u' →
        (GenFib.mk (withDim Q F.P₀.g hd) φ' fib v' basis : GenFib T'.pol).IsCoord u' (fun i => j (c i)) := by sorry
