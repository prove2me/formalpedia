-- Prove2me | Theorems.hex_83.hex_d4.Thm_GlobalTheory_HtGen_prod_zpow_of_injective
-- name    : GlobalTheory.HtGen.prod_zpow_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T07:05:50.501547+00:00
-- url     : https://prove2.me/theorems/83d42dd6-506c-5338-a23b-9a626b0ed373
-- title:
--   Ht Gen: prod zpow of injective
-- statement:
--   The Ht Gen construction uses the prod zpow of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefPartialSums.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefPartialSums.lean#L138-L141

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescaling
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicatorsStatement
import Definitions.hex_22.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPowerStatement
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGeneratedStatement
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSplitNormalBaseStatement
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharTangentFamilyStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefPartialSums
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen
open GlobalTheory.LineNorm GlobalTheory.Cartier

theorem GlobalTheory.HtGen.prod_zpow_of_injective {α G : Type} [Fintype α] [CommGroup G] {k : ℕ} (e : Fin k → α) (he : Function.Injective e)
    (f : α → G) (n : α → ℤ) (s : ℤ) (h₀ : ∀ x, x ∉ Set.range e → n x = 0) (h₁ : ∀ i, n (e i) = s) :
    ∏ x, f x ^ n x = ∏ i, f (e i) ^ s := by sorry
