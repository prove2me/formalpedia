-- Prove2me | Theorems.hex_c8.hex_9e.Thm_GlobalTheory_CompanionTheory_ConstTermConj_conj_conditions
-- name    : GlobalTheory.CompanionTheory.ConstTermConj.conj_conditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:55:37.900821+00:00
-- url     : https://prove2.me/theorems/c89e4649-b583-532d-b0d1-01c4e8b13389
-- title:
--   Const Term Conj: conj conditions
-- statement:
--   The Const Term Conj construction uses the conj conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstTermEqZeroOfFrame.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstTermEqZeroOfFrame.lean#L58-L74

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfLinearIndependent
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_eb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstTermEqZeroOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstTermConj
open GlobalTheory.Cusp GlobalTheory.AutomorphicL2Unitary GlobalTheory.MixModel
variable {D : D7} {V : HSp D} {r : ℕ}

theorem GlobalTheory.CompanionTheory.ConstTermConj.conj_conditions {C₁ C₂ : Matrix (Fin V.rank) (Fin r) D.host.E}
    (g₀ gi : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (h1 : g₀ * gi = 1)
    (hC : g₀ * C₁ = C₂) (hC' : gi * C₂ = C₁) (hH : C₂ᴴ * V.gram * g₀ = C₁ᴴ * V.gram)
    (m : Mx D V.rank V.rank) (a1 : m ⬝ rat C₁ = 0) (a2 : rat (C₁ᴴ * V.gram) ⬝ m = 0)
    (a3 : ∀ x : Fin V.rank → D.host.E, (C₁ᴴ * V.gram).mulVec x = 0 →
      ∃ a : Fin r → AE D, m.mulVec (fun i => incA D (x i)) = (rat C₁).mulVec a) :
    (rat g₀ ⬝ m ⬝ rat gi) ⬝ rat C₂ = 0 ∧ rat (C₂ᴴ * V.gram) ⬝ (rat g₀ ⬝ m ⬝ rat gi) = 0 ∧
      ∀ x : Fin V.rank → D.host.E, (C₂ᴴ * V.gram).mulVec x = 0 →
        ∃ a : Fin r → AE D, (rat g₀ ⬝ m ⬝ rat gi).mulVec (fun i => incA D (x i)) = (rat C₂).mulVec a := by sorry
