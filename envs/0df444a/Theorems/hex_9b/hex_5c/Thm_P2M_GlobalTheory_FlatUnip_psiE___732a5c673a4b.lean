-- Prove2me | Theorems.hex_9b.hex_5c.Thm_P2M_GlobalTheory_FlatUnip_psiE___732a5c673a4b
-- name    : P2M_GlobalTheory_FlatUnip_psiE___732a5c673a4b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:31:38.578955+00:00
-- url     : https://prove2.me/theorems/9b5c3e3d-8dd2-59d7-8fe8-3b5102b7c509
-- title:
--   P2 M Global Theory Flat Unip psi E   732a5c673a4b: P2 M Global Theory Flat Unip psi E   732a5c673a4b
-- statement:
--   The P2 M Global Theory Flat Unip psi E   732a5c673a4b construction uses the P2 M Global Theory Flat Unip psi E   732a5c673a4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFlatMapLocalUnipotentTranslationLaw.lean#L216-L218

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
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

theorem P2M_GlobalTheory_FlatUnip_psiE___732a5c673a4b {ψ : AddChar (AF D.host.F) ℂ} {ψk : AddChar k Circle} (h : p.IsChar ψ ψk) (x : k) :
    psiE ψ (p.ι (p.xi * x)) = ψk x := by sorry

alias «GlobalTheory».«FlatUnip».«psiE_ι» := P2M_GlobalTheory_FlatUnip_psiE___732a5c673a4b
