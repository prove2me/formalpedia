-- Prove2me | Theorems.hex_4c.hex_4f.Thm_GlobalTheory_SeriesCompare_exists_move
-- name    : GlobalTheory.SeriesCompare.exists_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:42.900595+00:00
-- url     : https://prove2.me/theorems/4c4f7b2f-8335-5e81-9e59-6b660e4865ed
-- title:
--   Series Compare: exists move
-- statement:
--   The Series Compare construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L300-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L300-L326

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
variable {C : Type} [NormedField C] {N N' M M' : NumD C} {n : ℕ} (I : NumD.Hom (RingHom.id C) N M)
  (I' : NumD.Hom (RingHom.id C) N' M')

theorem GlobalTheory.SeriesCompare.exists_move (hI : ∀ k, Function.Bijective (qMap I k)) (hI' : ∀ k, Function.Bijective (qMap I' k))
    (w : TowerIso N N' n) : ∃ w₀ : TowerIso M M' n, ∀ j p, w₀.io j (qMap I _ p) = qMap I' _ (w.io j p) := by sorry
