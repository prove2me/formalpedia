-- Prove2me | Theorems.hex_cc.hex_e1.Thm_GlobalTheory_FlatUnip_exists_levi
-- name    : GlobalTheory.FlatUnip.exists_levi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:30:41.451485+00:00
-- url     : https://prove2.me/theorems/cce1169b-90f9-5dbe-9958-fce59528c94c
-- title:
--   Flat Unip: exists levi
-- statement:
--   The Flat Unip construction uses the exists levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L273-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L273-L332

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem GlobalTheory.FlatUnip.exists_levi {ψ : AddChar (AF D.host.F) ℂ} {ψk : AddChar k Circle} (hψ : p.IsChar ψ ψk) {ρ c : ℕ} (J : JacLev D ρ)
    (s hh : k) {n : Type} [Fintype n] [DecidableEq n] (G₀ : Frame k J.W₀.rank n) (FW : Frame k J.W.rank (n ⊕ Fin c))
    (hJ : p.IsJacFrame J s hh G₀ FW) (u : GL (Fin c) k) (h0 : ∀ l l', l' < l → u.val l l' = 0) (h1 : ∀ l, u.val l l = 1)
    (hb : ∀ l l' : Fin c, l.val < ρ → ρ ≤ l'.val → u.val l l' = 0) :
    ∃ a ∈ UX D ρ, p.IsLoc FW (J.d.levi a) (GlobalTheory.RootEx.embA n u) ∧
      psiFlag ψ J.d (J.d.levi a) = ψk (GlobalTheory.RootEx.simpleSum (GlobalTheory.RootEx.embA n u)) := by sorry
