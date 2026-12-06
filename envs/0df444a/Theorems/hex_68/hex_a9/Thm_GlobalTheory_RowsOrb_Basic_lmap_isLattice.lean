-- Prove2me | Theorems.hex_68.hex_a9.Thm_GlobalTheory_RowsOrb_Basic_lmap_isLattice
-- name    : GlobalTheory.RowsOrb.Basic.lmap_isLattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:44:30.711087+00:00
-- url     : https://prove2.me/theorems/68a9dce9-e095-508a-886c-12e762a65c06
-- title:
--   Basic: lmap is Lattice
-- statement:
--   The Basic construction uses the lmap is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitLatticeUnimodularAndPrimitive.lean#L122-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitLatticeUnimodularAndPrimitive.lean#L122-L152

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisBis
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.RowsOrb.Basic.lmap_isLattice (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : Submodule.IsLattice D.host.E Λ) : Submodule.IsLattice D.host.E (Lmap X u Λ) := by sorry
