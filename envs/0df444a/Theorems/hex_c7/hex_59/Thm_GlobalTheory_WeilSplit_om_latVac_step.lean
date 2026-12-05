-- Prove2me | Theorems.hex_c7.hex_59.Thm_GlobalTheory_WeilSplit_om_latVac_step
-- name    : GlobalTheory.WeilSplit.om_latVac_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:57.604574+00:00
-- url     : https://prove2.me/theorems/c759da23-0e10-52a7-8b04-d3c15a13f989
-- title:
--   Weil Split: om lat Vac step
-- statement:
--   The Weil Split construction uses the om lat Vac step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L196-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L196-L221

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.WeilSplit.om_latVac_step {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f) {e e' : AE D} (he : IsSplitIdem D e)
    (a0 : e' * e' = e') (a1 : e * e' = 0) (a2 : e' * cA D e = 0) (a3 : e' * cA D e' = 0)
    (ih : ∀ (g : GA D S) (h : GA D T), SuppAt e' S g → SuppAt e' T h →
      (∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T g h u ∈ latO S T ΛS ΛT fun _ => True) →
      ∀ x y, IsDetAt e' S g x → IsDetAt e' T h y → om (g, h) f = ((splitFacO χS χT x y : Circle) : ℂ) • f)
    {g : GA D S} {h : GA D T} (hg : SuppAt (e + e') S g) (hh : SuppAt (e + e') T h)
    (hL : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T g h u ∈ latO S T ΛS ΛT fun _ => True)
    {x y : (AE D)ˣ} (hx : IsDetAt (e + e') S g x) (hy : IsDetAt (e + e') T h y) :
    om (g, h) f = ((splitFacO χS χT x y : Circle) : ℂ) • f := by sorry
