-- Prove2me | Theorems.hex_49.hex_ac.Thm_GlobalTheory_HalfGeo_map_minorAt
-- name    : GlobalTheory.HalfGeo.map_minorAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:15:45.632253+00:00
-- url     : https://prove2.me/theorems/49acda84-f378-5edd-83fb-be5c5d7a7933
-- title:
--   Half Geo: map minor At
-- statement:
--   The Half Geo construction uses the map minor At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvergenceResult.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvergenceResult.lean#L20-L24

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_69.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResult
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.map_minorAt {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {n g : ℕ} (M : Matrix (Fin n) (Fin g) K)
    (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin n) : f (minorAt M k hk σ) = minorAt (M.map f) k hk σ := by sorry
