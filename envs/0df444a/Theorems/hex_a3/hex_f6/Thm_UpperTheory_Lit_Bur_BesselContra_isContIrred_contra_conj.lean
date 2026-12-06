-- Prove2me | Theorems.hex_a3.hex_f6.Thm_UpperTheory_Lit_Bur_BesselContra_isContIrred_contra_conj
-- name    : UpperTheory.Lit.Bur.BesselContra.isContIrred_contra_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:16:32.554661+00:00
-- url     : https://prove2.me/theorems/a3f68fef-a1e1-5aad-9d42-09420551fe48
-- title:
--   Bessel Contra: is Cont Irred contra conj
-- statement:
--   The Bessel Contra construction uses the is Cont Irred contra conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContragredientConjDefiniteUnitaryIsContIrred.lean#L7-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContragredientConjDefiniteUnitaryIsContIrred.lean#L7-L69

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_aa.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContragredientConjDefiniteUnitaryIsContIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselContra

theorem UpperTheory.Lit.Bur.BesselContra.isContIrred_contra_conj : ∀ {m : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {J₀ A Ai : Matrix (Fin m) (Fin m) ℂ} (h1 : A * Ai = 1) (h2 : Ai * A = 1) (hA : Aᴴ * J₀ * A = 1) {π₀ : Matrix (Fin m) (Fin m) ℂ → Module.End ℂ W} (hπ : IsContIrred (Formalism.QuantumDeterminants.UH J₀) π₀), IsContIrred (Formalism.QuantumDeterminants.UH (1 : Matrix (Fin m) (Fin m) ℂ)) (fun h => ((π₀ (A * hᴴ * Ai)).dualMap : Module.End ℂ (Module.Dual ℂ W))) := by sorry
