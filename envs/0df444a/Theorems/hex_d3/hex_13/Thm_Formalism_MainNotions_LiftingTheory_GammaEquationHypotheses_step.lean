-- Prove2me | Theorems.hex_d3.hex_13.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_step
-- name    : Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses.step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:00:23.586439+00:00
-- url     : https://prove2.me/theorems/d313502d-394b-581d-8fe8-905e831a39e6
-- title:
--   Gamma Equation Hypotheses: step
-- statement:
--   The Gamma Equation Hypotheses construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L723-L738
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L723-L738

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]
variable {v : AddValuation LL (WithTop ℚ)} {p : ℕ} {P : A} {U : O} {g : D →ₗ[O] D}
  {N : Submodule O D} {d : ℕ} {b : Fin d → D}
open Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
variable (H : GammaEquationHypotheses v p P U g N b)
include H

theorem Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses.step (R k j : ℕ) (w z : D) (ξ yR : Fin d → O) (x' : D) (hx' : x' ∈ N)
    (E1 : g w - w - ((p : ℕ) : O) ^ k • z = P ^ R • (h3β b ξ + P • x')) :
    ∃ x'' ∈ N, g (((p : ℕ) : O) ^ j • w + P ^ R • h3β b yR) -
        (((p : ℕ) : O) ^ j • w + P ^ R • h3β b yR) - ((p : ℕ) : O) ^ (k + j) • z =
      P ^ R • h3β b (((p : ℕ) : O) ^ j • ξ + (U ^ R - 1) • yR) + P ^ (R + 1) • x'' := by sorry
