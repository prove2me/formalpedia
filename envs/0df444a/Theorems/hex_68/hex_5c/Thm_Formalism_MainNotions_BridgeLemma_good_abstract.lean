-- Prove2me | Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_good_abstract
-- name    : Formalism.MainNotions.BridgeLemma.good_abstract
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:34.704178+00:00
-- url     : https://prove2.me/theorems/685cd02f-1da7-56e8-9e8e-18a62ba0631d
-- title:
--   Bridge Lemma: good abstract
-- statement:
--   The Bridge Lemma construction uses the good abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L551-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L551-L583

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Finset
open scoped ComplexOrder
variable {P ι : Type}

theorem Formalism.MainNotions.BridgeLemma.good_abstract (good : P → Prop) (K Kt Kg : P → P → ℂ) (c0 c : ι → P → ℂ) (R : Finset ι) (Dsup : ℝ)
    (n0 φ e : P → ℝ) (hn0 : ∀ w, 0 ≤ n0 w)
    (hKe : ∀ p q, K p q = (Dsup : ℂ) * Kt p q / ((φ p * φ q : ℝ) : ℂ))
    (hc : ∀ ρ w, c ρ w = c0 ρ w * ((e w : ℝ) : ℂ))
    (hde : ∀ ρ w, c0 ρ w ≠ 0 → (Real.sqrt (n0 w) * φ w)⁻¹ = e w)
    (h1 : ∀ (J : Type) [Fintype J] (w : J → P), (∀ x, good (w x)) →
      ((Dsup : ℂ) • (Matrix.of fun x y => Kt (w x) (w y)) -
        Matrix.of fun x y => Kg (w x) (w y) / ((Real.sqrt (n0 (w x) * n0 (w y)) : ℝ) : ℂ)).PosSemidef)
    (h2 : ∀ (J : Type) [Fintype J] (w : J → P), (∀ x, good (w x)) →
      (Matrix.of fun x y => Kg (w x) (w y) - ∑ ρ ∈ R, c0 ρ (w x) * star (c0 ρ (w y))).PosSemidef)
    (Xg : Finset P) (a : P → ℂ) (hX : ∀ p ∈ Xg, good p) :
    0 ≤ ∑ p ∈ Xg, ∑ q ∈ Xg, star (a p) * (K p q - ∑ ρ ∈ R, c ρ p * star (c ρ q)) * a q := by sorry
