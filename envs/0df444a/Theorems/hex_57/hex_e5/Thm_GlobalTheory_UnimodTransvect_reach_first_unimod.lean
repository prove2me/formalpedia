-- Prove2me | Theorems.hex_57.hex_e5.Thm_GlobalTheory_UnimodTransvect_reach_first_unimod
-- name    : GlobalTheory.UnimodTransvect.reach_first_unimod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:21.5137+00:00
-- url     : https://prove2.me/theorems/57e54194-a0a3-51d7-93c4-a81d6fdb28ef
-- title:
--   Unimod Transvect: reach first unimod
-- statement:
--   The Unimod Transvect construction uses the reach first unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L66-L85

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
open GlobalTheory GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
variable {n : ℕ}

theorem GlobalTheory.UnimodTransvect.reach_first_unimod {s : ℕ} (hS : StableRangeLe R s) (hn : s ≤ n) (v f : Fin (n + 1) → R)
    (hfv : f ⬝ᵥ v = 1) :
    ∃ g : GL (Fin (n + 1)) R, ∃ c : Fin n → R, ∑ i, c i * ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v) i.castSucc = 1 := by sorry
