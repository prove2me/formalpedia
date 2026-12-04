-- Prove2me | Theorems.hex_7b.hex_26.Thm_GlobalTheory_ImageHeightUnique_map_span
-- name    : GlobalTheory.ImageHeightUnique.map_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:20.41158+00:00
-- url     : https://prove2.me/theorems/7b2616a0-15b6-55ea-8452-aa933567de4c
-- title:
--   Image Height Unique: map span
-- statement:
--   The Image Height Unique construction uses the map span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsImageHeightUnique.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsImageHeightUnique.lean#L33-L39

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.ImageHeightUnique
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {N : ℕ}
omit [NumberField K]

theorem GlobalTheory.ImageHeightUnique.map_span (b b' : Basis (Fin N) K V) {n : ℕ} (w : Matrix (Fin N) (Fin n) K) :
    (Submodule.span (𝓞 K) (Set.range fun k => ∑ j, w j k • b' j)).map (b.equivFun.toLinearMap.restrictScalars (𝓞 K)) =
      Submodule.span (𝓞 K) (Set.range (b.toMatrix b' * w).col) := by sorry
