-- Prove2me | Theorems.hex_82.hex_03.Thm_GlobalTheory_TorRef_associated_of_associated_heightOne
-- name    : GlobalTheory.TorRef.associated_of_associated_heightOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:49.697214+00:00
-- url     : https://prove2.me/theorems/8203ab0e-a5a1-50a9-a382-8754020c8287
-- title:
--   Tor Ref: associated of associated height One
-- statement:
--   The Tor Ref construction uses the associated of associated height One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RegularFnAgreeOnOverlap.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RegularFnAgreeOnOverlap.lean#L36-L61

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompatStatement
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormalStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtaleStatement
import Definitions.hex_43.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvrStatement
import Definitions.hex_02.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnAgreeOnOverlap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.associated_of_associated_heightOne {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Associated (algebraMap A (Localization.AtPrime p) a) (algebraMap A (Localization.AtPrime p) b)) :
    Associated a b := by sorry
