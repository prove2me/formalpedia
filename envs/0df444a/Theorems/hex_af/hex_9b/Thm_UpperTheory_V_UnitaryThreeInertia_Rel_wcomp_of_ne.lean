-- Prove2me | Theorems.hex_af.hex_9b.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_wcomp_of_ne
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.wcomp_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:43.845838+00:00
-- url     : https://prove2.me/theorems/af9b22a0-78e2-4616-8107-bcf2b622ecc0
-- title:
--   Rel: wcomp of ne
-- statement:
--   The Rel construction uses the wcomp of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L109-L115

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.wcomp_of_ne {O σ : Type} [CommRing O] (wt : σ → ℤ) {i j : ℤ} (h : i ≠ j) {f : MvPowerSeries σ O}
    (hf : f ∈ wtPart O wt i) : wcomp O wt j f = 0 := by sorry
