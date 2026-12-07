-- Prove2me | Theorems.hex_c3.hex_49.Thm_GlobalTheory_LocGrp_mulVec_eq_add_of_block_triangular_action
-- name    : GlobalTheory.LocGrp.mulVec_eq_add_of_block_triangular_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:52:17.826861+00:00
-- url     : https://prove2.me/theorems/c34945dc-cb3a-5d91-a3ce-265a454b2354
-- title:
--   Loc Grp: mul Vec eq add of block triangular action
-- statement:
--   The Loc Grp construction uses the mul Vec eq add of block triangular action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L109-L114

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem GlobalTheory.LocGrp.mulVec_eq_add_of_block_triangular_action {R : Type} [CommRing R] {a b c : ℕ} {M : Matrix (Fin a) (Fin a) R} {X : Matrix (Fin a) (Fin b) R}
    {O : Matrix (Fin a) (Fin c) R} {T : Matrix (Fin b) (Fin b) R} {B : Matrix (Fin b) (Fin c) R} (eX : M * X = X + X * T)
    (e0 : M * O = O + X * B) {y u v} (ey : y = X *ᵥ u + O *ᵥ v) : M *ᵥ y = y + X *ᵥ (T *ᵥ u + B *ᵥ v) := by sorry
