-- Prove2me | Theorems.hex_8d.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_TwC_shift_abs
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.TwC.shift_abs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:43:29.20053+00:00
-- url     : https://prove2.me/theorems/8dc29a69-2bee-5eb1-9b35-0fbfae4d6a6b
-- title:
--   Tw C: shift abs
-- statement:
--   The Tw C construction uses the shift abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationEquivariant.lean#L258-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationEquivariant.lean#L258-L270

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_c8.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.TwC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.BZPhiPG.TwC.shift_abs {t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (T : W →ₗ[ℂ] W')
    {F F' : (Fin (t + 1) → k) → W} (l : IsLocallyConstant F) (c : HasCompactSupport F)
    (l' : IsLocallyConstant F') (c' : HasCompactSupport F') (e : Fin (t + 1) → k)
    (hpt : ∀ d, T (F' d) = T (F (d + e))) :
    T (@GlobalTheory.CompanionTheory.Rodier.smInt _ _ (borel _) _ _ (muD k (t + 1)) (fun d => chi ψ d • F' d)) =
      ((Circle.toUnits (ψ (e (Fin.last t))) : ℂˣ) : ℂ) •
        T (@GlobalTheory.CompanionTheory.Rodier.smInt _ _ (borel _) _ _ (muD k (t + 1)) (fun d => chi ψ d • F d)) := by sorry
