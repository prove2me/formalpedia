-- Prove2me | Theorems.hex_4a.hex_d1.Thm_GlobalTheory_ArchHalfTurn_fst_toMixed
-- name    : GlobalTheory.ArchHalfTurn.fst_toMixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:19:46.655953+00:00
-- url     : https://prove2.me/theorems/4ad10707-9047-52ed-956a-c08b6c20a559
-- title:
--   Arch Half Turn: fst to Mixed
-- statement:
--   The Arch Half Turn construction uses the fst to Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L46-L49

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn

theorem GlobalTheory.ArchHalfTurn.fst_toMixed {F : Type} [Field F] (y : InfiniteAdeleRing F) (w : {w : InfinitePlace F // w.IsReal}) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace F y).1 w =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (y w.1) := by sorry
