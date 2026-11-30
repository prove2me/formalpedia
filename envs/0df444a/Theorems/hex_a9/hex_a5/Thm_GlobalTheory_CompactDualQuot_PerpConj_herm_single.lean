-- Prove2me | Theorems.hex_a9.hex_a5.Thm_GlobalTheory_CompactDualQuot_PerpConj_herm_single
-- name    : GlobalTheory.CompactDualQuot.PerpConj.herm_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:06.082382+00:00
-- url     : https://prove2.me/theorems/a9a5d238-cdc6-5b01-a796-a925190a3fb1
-- title:
--   Perp Conj: herm single
-- statement:
--   The Perp Conj construction uses the herm single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrthogonalComplementUnitaryEmbeddingConjBlock.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrthogonalComplementUnitaryEmbeddingConjBlock.lean#L35-L40

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_2d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompactDualQuot GlobalTheory.CompactDualQuot.PerpConj
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.CompactDualQuot.PerpConj.herm_single (a b : Fin P ⊕ Fin Q) :
    herm (Pi.single b 1 : Sp P Q) (Pi.single a 1) = if a = b then (sg a : ℂ) else 0 := by sorry
