-- Prove2me | Theorems.hex_ba.hex_b3.Thm_GlobalTheory_cDvr_of_isEtaleCompletion
-- name    : GlobalTheory.cDvr_of_isEtaleCompletion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:41.953423+00:00
-- url     : https://prove2.me/theorems/bab365e6-e310-51ff-9390-59afff1ef4d9
-- title:
--   Global Theory: c Dvr of is Etale Completion
-- statement:
--   The Global Theory construction uses the c Dvr of is Etale Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaleCompletionDvrInjective.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaleCompletionDvrInjective.lean#L8-L42

import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionDvrInjective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory

theorem GlobalTheory.cDvr_of_isEtaleCompletion (A R : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing R]
    [IsDomain R] [IsLocalRing R] (φ : A →+* R) (hR : IsCN R) (hφ : IsEtaleCompletion φ) :
    CDvr R ∧ Function.Injective φ ∧ ∀ a b : A, Associated (φ a) (φ b) → Associated a b := by sorry
