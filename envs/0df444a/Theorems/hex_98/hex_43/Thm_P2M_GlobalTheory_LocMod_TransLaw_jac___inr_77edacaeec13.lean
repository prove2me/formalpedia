-- Prove2me | Theorems.hex_98.hex_43.Thm_P2M_GlobalTheory_LocMod_TransLaw_jac___inr_77edacaeec13
-- name    : P2M_GlobalTheory_LocMod_TransLaw_jac___inr_77edacaeec13
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:56:01.912174+00:00
-- url     : https://prove2.me/theorems/98432d53-f91e-5d5f-bb9f-b853177aa99a
-- title:
--   P2 M Global Theory Loc Mod Trans Law jac   inr 77edacaeec13: P2 M Global Theory Loc Mod Trans Law jac   inr 77edacaeec13
-- statement:
--   The P2 M Global Theory Loc Mod Trans Law jac   inr 77edacaeec13 construction uses the P2 M Global Theory Loc Mod Trans Law jac   inr 77edacaeec13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L186-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L186-L211

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ρ : ℕ} {J : JacLev D ρ} {s hh : k} {n' : Type} [Fintype n'] [DecidableEq n'] {c : ℕ}
  {G₀ : Frame k J.W₀.rank n'} {FW : Frame k J.W.rank (n' ⊕ Fin c)}

theorem P2M_GlobalTheory_LocMod_TransLaw_jac___inr_77edacaeec13 (h : p.IsJacFrame J s hh G₀ FW) (hs : s ≠ 0) (hhh : hh ≠ 0) (hξ : p.xi ≠ 0) (i : Fin ρ) (j : Fin c)
    (hij : j.val + i.val + 1 = 2 * ρ) (col : Fin J.W.rank) :
    FW.γ (Sum.inr j) col = (s * (hh / p.xi) * (-1 / p.xi) ^ (ρ - 1 - i.val))⁻¹ * p.pr (J.d.qY i col) := by sorry

alias «GlobalTheory».«LocMod».«TransLaw».«jac_γ_inr» := P2M_GlobalTheory_LocMod_TransLaw_jac___inr_77edacaeec13
