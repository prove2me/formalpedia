-- Prove2me | Theorems.hex_da.hex_d1.Thm_GlobalTheory_BcFib_sieg_sub_vdmVal
-- name    : GlobalTheory.BcFib.sieg_sub_vdmVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:26:50.553526+00:00
-- url     : https://prove2.me/theorems/dad1800a-e609-5e03-9b53-f5bc4650bf6a
-- title:
--   Bc Fib: sieg sub vdm Val
-- statement:
--   The Bc Fib construction uses the sieg sub vdm Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelVandermondeLimitVolume.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelVandermondeLimitVolume.lean#L21-L25

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeVandermondeSumStatement
import Definitions.hex_90.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClassStatement
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolume
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory GlobalTheory.BcFib

theorem GlobalTheory.BcFib.sieg_sub_vdmVal {D : D7} (Y : DV.ShimX D.what₂.Tau) (R : ℝ) :
    sieg Y ∅ R - vdmVal Y R = Y.arMix ∅ R 1 (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau Y.N
        (lamA D.what₂.Tau Y.N Y.j ^ (dimGr D.what₂.Tau Y.N Y.j - 1) *
          (fibPt D.what₂.Tau Y.N Y.j - vdmCl D.what₂.Tau Y.N Y.j))) := by sorry
