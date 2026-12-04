-- Prove2me | Theorems.hex_93.hex_b5.Thm_GlobalTheory_LowTypeRestriction_distOne_conj
-- name    : GlobalTheory.LowTypeRestriction.distOne_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:05.247413+00:00
-- url     : https://prove2.me/theorems/93b50c2c-e4d1-52d2-8bf3-94db1a7ed77c
-- title:
--   Low Type Restriction: dist One conj
-- statement:
--   The Low Type Restriction construction uses the dist One conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L24-L36

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec

theorem GlobalTheory.LowTypeRestriction.distOne_conj {n : ℕ} {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ unitaryGroup (Fin n) ℂ)
    (x : Matrix (Fin n) (Fin n) ℂ) : distOne (kᴴ * x * k) = distOne x := by sorry
