-- Prove2me | Theorems.hex_7d.hex_b1.Thm_GlobalTheory_CompanionTheory_GE_Close_exists_ideal_of_statement
-- name    : GlobalTheory.CompanionTheory.GE.Close.exists_ideal_of_statement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:58:29.343566+00:00
-- url     : https://prove2.me/theorems/7db1ea51-2e31-5220-aaa1-8c0a3192ff5f
-- title:
--   Close: exists ideal of statement
-- statement:
--   The Close construction uses the exists ideal of statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeClosedOfStatement.lean#L206-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeClosedOfStatement.lean#L206-L234

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [X.Over (Spec (.of R))]

theorem GlobalTheory.CompanionTheory.GE.Close.exists_ideal_of_statement [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (hS : Statement I (⊥ : X.IdealSheafData)) (J Q : ℕ → X.IdealSheafData)
    (hQ : ∀ e, subOf (Q e) = powSub I (𝟙_ X.Modules) (e + 1)) (hJQ : ∀ e, Q e ≤ J e)
    (hsucc : ∀ e, J e = J (e + 1) ⊔ Q e)
    (hprop : IsProper ((J 0).subschemeι ≫ (X ↘ Spec (.of R)))) :
    ∃ JB : X.IdealSheafData, IsProper (JB.subschemeι ≫ (X ↘ Spec (.of R))) ∧
      ∀ e, JB ⊔ Q e = J e := by sorry
