-- Prove2me | Theorems.hex_a5.hex_50.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_fib2
-- name    : Formalism.L2.SG.Pf.NcReal.JX.CovB.fib2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:54:46.83268+00:00
-- url     : https://prove2.me/theorems/a550b6ec-34f7-5a32-95ed-1e86f00842af
-- title:
--   Cov B: fib2
-- statement:
--   The Cov B construction uses the fib2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MeasurablePinv.lean#L22-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MeasurablePinv.lean#L22-L83

import Mathlib
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_89.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BoxFundT
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] (μ : Measure V) [SigmaFinite μ]
  [μ.IsAddRightInvariant]

theorem Formalism.L2.SG.Pf.NcReal.JX.CovB.fib2 (Γ : AddSubgroup (V × V)) [Countable Γ] (A₁ A₂ : AddSubgroup V)
    (hA₁ : ∀ x, x ∈ A₁ ↔ ∃ y, (x, y) ∈ Γ) (hA₂ : ∀ y, y ∈ A₂ ↔ ((0 : V), y) ∈ Γ)
    (F₁ F₂ : Set V) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hd₁ : ∀ v, ∃! a : A₁, (a : V) + v ∈ F₁) (hd₂ : ∀ v, ∃! a : A₂, (a : V) + v ∈ F₂)
    (K : Set (V × V)) (hK : MeasurableSet K) (hKd : ∀ g, ∃! γ : Γ, (γ : V × V) + g ∈ K) :
    (μ.prod μ) K = μ F₁ * μ F₂ := by sorry
