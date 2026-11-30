-- Prove2me | Theorems.hex_57.hex_27.Thm_Formalism_MainNotions_BridgeLemma_dom_abstract
-- name    : Formalism.MainNotions.BridgeLemma.dom_abstract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:31.687853+00:00
-- url     : https://prove2.me/theorems/57275839-86b9-5844-810c-8460f565aa2c
-- title:
--   Bridge Lemma: dom abstract
-- statement:
--   The Bridge Lemma construction uses the dom abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L585-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L585-L613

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

theorem Formalism.MainNotions.BridgeLemma.dom_abstract (good : P → Prop) (K : P → P → ℂ) (c : ι → P → ℂ) (R : Finset ι)
    (hbad : ∀ ρ w, ¬ good w → c ρ w = 0) (hmix : ∀ p q, good p → ¬ good q → K p q = 0 ∧ K q p = 0) (hPSD : PSDK K)
    (hgood : ∀ (Xg : Finset P) (a : P → ℂ), (∀ p ∈ Xg, good p) →
      0 ≤ ∑ p ∈ Xg, ∑ q ∈ Xg, star (a p) * (K p q - ∑ ρ ∈ R, c ρ p * star (c ρ q)) * a q) :
    KLE (fun h h' => ∑ ρ ∈ R, c ρ h * star (c ρ h')) K := by sorry
