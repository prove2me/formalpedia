-- Prove2me | Theorems.hex_af.hex_68.Thm_CrystallineSemistableComparison_RelDim_uniq
-- name    : CrystallineSemistableComparison.RelDim.uniq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:17.962097+00:00
-- url     : https://prove2.me/theorems/af687e54-a9d3-4a75-bc15-c5b1c0817b33
-- title:
--   Rel Dim: uniq
-- statement:
--   The Rel Dim construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L38-L44

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.RelDim.uniq {n m : ℕ} {U : (Spec (CommRingCat.of K)).Opens} (W : X.Opens) [Nonempty W] (e : W ≤ f ⁻¹ᵁ U)
    (hn : RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U W e).hom)
    (hm : RingHom.IsStandardSmoothOfRelativeDimension m (f.appLE U W e).hom) : n = m := by sorry
