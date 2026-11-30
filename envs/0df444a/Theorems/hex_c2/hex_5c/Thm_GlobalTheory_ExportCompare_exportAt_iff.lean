-- Prove2me | Theorems.hex_c2.hex_5c.Thm_GlobalTheory_ExportCompare_exportAt_iff
-- name    : GlobalTheory.ExportCompare.exportAt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:05.695487+00:00
-- url     : https://prove2.me/theorems/c25c52d5-028b-5c4c-b394-d9af0975d176
-- title:
--   Export Compare: export At iff
-- statement:
--   The Export Compare construction uses the export At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L697-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L697-L734

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)
open Classical

theorem GlobalTheory.ExportCompare.exportAt_iff (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat bkP.ex) (N0 : X.Tw → ℕ) (i : X.Tw)
    (hE : ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, E.Dat0 i j b = Set.univ) (hQ : AwaySpans bkP.ex i) :
    ToricLatticeDenominators.exportAt bkP N0 i ↔ (SetHyp bkP i → RankAt bkP.ex E i) ∧ exportAll bkP bkP.ex E N0 i := by sorry
