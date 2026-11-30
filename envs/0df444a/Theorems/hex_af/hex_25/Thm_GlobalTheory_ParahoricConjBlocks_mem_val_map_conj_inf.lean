-- Prove2me | Theorems.hex_af.hex_25.Thm_GlobalTheory_ParahoricConjBlocks_mem_val_map_conj_inf
-- name    : GlobalTheory.ParahoricConjBlocks.mem_val_map_conj_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:45.667187+00:00
-- url     : https://prove2.me/theorems/af25233e-01cc-4a70-98c7-983ca622d952
-- title:
--   Parahoric Conj Blocks: mem val map conj inf
-- statement:
--   The Parahoric Conj Blocks construction uses the mem val map conj inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L117-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L117-L132

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ParahoricConjBlocks.mem_val_map_conj_inf {n : Type} [Fintype n] [DecidableEq n] (K : Subgroup (GL n k)) (t : GL n k)
    (y : Matrix n n k) :
    y ∈ Units.val '' ((K.map (MulAut.conj t).toMonoidHom ⊓ K : Subgroup (GL n k)) : Set (GL n k)) ↔
      y ∈ Units.val '' (K : Set (GL n k)) ∧
        (t⁻¹ : GL n k).val * y * t.val ∈ Units.val '' (K : Set (GL n k)) := by sorry
