-- Prove2me | Theorems.hex_5b.hex_14.Thm_GlobalTheory_TorRef_AddDiv_evalZ_comb_one
-- name    : GlobalTheory.TorRef.AddDiv.evalZ_comb_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:20.695006+00:00
-- url     : https://prove2.me/theorems/5b14b97b-8354-5e28-a5df-046f9d9623ef
-- title:
--   Add Div: eval Z comb one
-- statement:
--   The Add Div construction uses the eval Z comb one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorAdd.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorAdd.lean#L28-L33

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorAdd
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb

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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.AddDiv

theorem GlobalTheory.TorRef.AddDiv.evalZ_comb_one {O : Type} [CommRing O] (ψ φ : InvFun O) {M : Type} [AddCommGroup M] [Module O M]
    [Module.Finite O M] (be : LinearMap.BilinForm ℤ M) :
    (comb 1 ψ 1 φ).evalZ be = ψ.evalZ be + φ.evalZ be := by sorry
