-- Prove2me | Theorems.hex_75.hex_a5.Thm_GlobalTheory_LocSympl_psi_sympl_up
-- name    : GlobalTheory.LocSympl.psi_sympl_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:57:58.094679+00:00
-- url     : https://prove2.me/theorems/75a5c095-c430-5130-8879-2c28d934fcad
-- title:
--   Loc Sympl: psi sympl up
-- statement:
--   The Loc Sympl construction uses the psi sympl up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L90-L94

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSympl
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem GlobalTheory.LocSympl.psi_sympl_up (p : Place D k) {S T : HSp D} (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
    (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle) (hχ : p.IsChar ψ ψk) (t : Matrix Y Y' k) (y : WO S T) :
    ψ (symplO S T (p.up FS FT t) y) = ψk (p.π (hO S T (p.up FS FT t) y)) := by sorry
