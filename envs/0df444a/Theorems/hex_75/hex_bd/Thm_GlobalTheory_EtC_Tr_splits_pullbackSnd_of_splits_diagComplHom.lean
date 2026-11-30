-- Prove2me | Theorems.hex_75.hex_bd.Thm_GlobalTheory_EtC_Tr_splits_pullbackSnd_of_splits_diagComplHom
-- name    : GlobalTheory.EtC.Tr.splits_pullbackSnd_of_splits_diagComplHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:48.723135+00:00
-- url     : https://prove2.me/theorems/75bd928b-803b-48a3-adad-82d4b8f9ff67
-- title:
--   Tr: splits pullback Snd of splits diag Compl Hom
-- statement:
--   The Tr construction uses the splits pullback Snd of splits diag Compl Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsPullbackSndOfSplitsDiagonalComplement.lean#L8-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsPullbackSndOfSplitsDiagonalComplement.lean#L8-L141

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_6b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsPullbackSndOfSplitsDiagonalComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.splits_pullbackSnd_of_splits_diagComplHom {Z X V : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f]
    (v : V ⟶ Z) (h : Splits (diagComplHom f) v) : Splits (pullback.snd f f) v := by sorry
