-- Prove2me | Theorems.hex_a7.hex_74.Thm_GlobalTheory_FrobFilt_eq_zero_of_affine
-- name    : GlobalTheory.FrobFilt.eq_zero_of_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:15.02549+00:00
-- url     : https://prove2.me/theorems/a774e82a-dba8-5ba6-90c1-820c324068f4
-- title:
--   Frob Filt: eq zero of affine
-- statement:
--   The Frob Filt construction uses the eq zero of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelFrobeniusNoEmbedding.lean#L74-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelFrobeniusNoEmbedding.lean#L74-L129

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FrobFilt
open TopologicalSpace
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}

theorem GlobalTheory.FrobFilt.eq_zero_of_affine (hB : GlobalTheory.IsNormalScheme B.X) (P : Pres B) {W : B.X.Opens}
    (hW : IsAffineOpen W) [Nonempty W] [Module.Free Γ(B.X, W) Γ(P.E, W)]
    [Module.Free Γ(B.X, W) Γ(P.E', W)] (s : Γ(P.mod, W))
    (hs : ∀ x ∈ W, IsGenSpecial B x → ∃ (V : B.X.Opens) (h : V ≤ W), x ∈ V ∧
      (Scheme.Modules.presheaf P.mod).map (homOfLE h).op s = 0) : s = 0 := by sorry
