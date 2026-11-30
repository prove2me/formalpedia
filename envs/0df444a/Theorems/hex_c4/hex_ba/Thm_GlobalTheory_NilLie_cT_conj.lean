-- Prove2me | Theorems.hex_c4.hex_ba.Thm_GlobalTheory_NilLie_cT_conj
-- name    : GlobalTheory.NilLie.cT_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:23:37.512057+00:00
-- url     : https://prove2.me/theorems/c4bad3de-9b7e-4df3-aaf5-9f260c8c2216
-- title:
--   Nil Lie: c T conj
-- statement:
--   The Nil Lie construction uses the c T conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsInStabilizerNilradicalLieTripleMulEqZero.lean#L239-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsInStabilizerNilradicalLieTripleMulEqZero.lean#L239-L240

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {n : ℕ}

theorem GlobalTheory.NilLie.cT_conj (M : Matrix (Fin n) (Fin n) ℂ) : cT (starRingEnd ℂ) M = Mᴴ := by sorry
