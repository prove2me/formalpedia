-- Prove2me | Theorems.hex_7b.hex_bf.Thm_P2M_GlobalTheory_TraitRank_evalZ_comb__db3d3fc41bde
-- name    : P2M_GlobalTheory_TraitRank_evalZ_comb__db3d3fc41bde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:10.965692+00:00
-- url     : https://prove2.me/theorems/7bbfa576-0c1e-5cc6-9333-a93766eaf5bd
-- title:
--   P2 M Global Theory Trait Rank eval Z comb  db3d3fc41bde: P2 M Global Theory Trait Rank eval Z comb  db3d3fc41bde
-- statement:
--   The P2 M Global Theory Trait Rank eval Z comb  db3d3fc41bde construction uses the P2 M Global Theory Trait Rank eval Z comb  db3d3fc41bde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorAmpleCriterion.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorAmpleCriterion.lean#L13-L19

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_92.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterion
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TraitRank

theorem P2M_GlobalTheory_TraitRank_evalZ_comb__db3d3fc41bde {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (a : ℕ)
    (ψ : InvFun O) (b : ℕ) (φ : InvFun O) (β : LinearMap.BilinForm ℤ X) :
    (comb a ψ b φ).evalZ β = a * ψ.evalZ β + b * φ.evalZ β := by sorry

alias «GlobalTheory».«TraitRank».«evalZ_comb'» := P2M_GlobalTheory_TraitRank_evalZ_comb__db3d3fc41bde
