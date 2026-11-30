-- Prove2me | Theorems.hex_9e.hex_5e.Thm_GlobalTheory_SeriesCompare_qMap_iff
-- name    : GlobalTheory.SeriesCompare.qMap_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:44.014168+00:00
-- url     : https://prove2.me/theorems/9e5efe96-d741-5ce6-a967-09ddaaea03bc
-- title:
--   Series Compare: q Map iff
-- statement:
--   The Series Compare construction uses the q Map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L266-L268

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {O : Type} [CommRing O] {N N' : NumD O} (I : NumD.Hom (RingHom.id O) N N')

theorem GlobalTheory.SeriesCompare.qMap_iff {k : ℕ} {p : N.QT k} {p' : N'.QT k} :
    (p'.1.1.toAdd = I.e p.1.1.toAdd ∧ I.Rel p.1.2 p'.1.2) ↔ p' = qMap I k p := by sorry
