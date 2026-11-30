-- Prove2me | Theorems.hex_51.hex_6e.Thm_GlobalTheory_Proof_ListFormLabels_tameGen_tg
-- name    : GlobalTheory.Proof.ListFormLabels.tameGen_tg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:19:28.629174+00:00
-- url     : https://prove2.me/theorems/516e7a4c-a3e8-5ef4-9b34-aba28bddf336
-- title:
--   List Form Labels: tame Gen tg
-- statement:
--   The List Form Labels construction uses the tame Gen tg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L38-L40

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.Proof.ListFormLabels.tameGen_tg (D : D7) (k : Fin 2) (v : D.nd.PlG k) :
    Formalism.MainNotions.N.TameGen D.nd (D.nd.plOm.1 (D.naut.plGw k v)) (D.ntypes.tg k v) := by sorry
