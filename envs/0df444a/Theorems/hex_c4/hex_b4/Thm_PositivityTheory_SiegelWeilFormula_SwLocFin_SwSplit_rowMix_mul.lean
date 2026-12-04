-- Prove2me | Theorems.hex_c4.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_mul
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.rowMix_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:01:51.192513+00:00
-- url     : https://prove2.me/theorems/c4b41911-52e5-5865-b627-0f06d429faee
-- title:
--   Sw Split: row Mix mul
-- statement:
--   The Sw Split construction uses the row Mix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L41-L45

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.rowMix_mul {A : Type} [CommRing A] {n M : ℕ} (P Q : Matrix (Fin n) (Fin n) A) (Y : Fin n → Fin M → A) :
    rowMix P (rowMix Q Y) = rowMix (P * Q) Y := by sorry
