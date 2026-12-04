-- Prove2me | Theorems.hex_b8.hex_9d.Thm_GlobalTheory_AbelianPartNorm_mem_of_integral
-- name    : GlobalTheory.AbelianPartNorm.mem_of_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:29:20.518733+00:00
-- url     : https://prove2.me/theorems/b89d2839-8cb2-5430-802c-6b76d7e64b1a
-- title:
--   Abelian Part Norm: mem of integral
-- statement:
--   The Abelian Part Norm construction uses the mem of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L166-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L166-L191

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm
open GlobalTheory.ThetaMean

theorem GlobalTheory.AbelianPartNorm.mem_of_integral {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
    (x : Fin g → ℂ) (hx : ∀ a b : Fin g → ℤ, ∃ k : ℤ, (k : ℝ) = (x ⬝ᵥ
      ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ
        star ((fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ)))).im) :
    ∃ a b : Fin g → ℤ, x = (fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ)) := by sorry
