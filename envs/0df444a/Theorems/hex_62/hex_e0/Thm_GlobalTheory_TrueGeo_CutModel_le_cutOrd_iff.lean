-- Prove2me | Theorems.hex_62.hex_e0.Thm_GlobalTheory_TrueGeo_CutModel_le_cutOrd_iff
-- name    : GlobalTheory.TrueGeo.CutModel.le_cutOrd_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:46:03.596423+00:00
-- url     : https://prove2.me/theorems/62e0d180-311a-5431-84aa-6a08e5524f24
-- title:
--   Cut Model: le cut Ord iff
-- statement:
--   The Cut Model construction uses the le cut Ord iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L79-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L79-L107

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
omit [NumberField F] [NumberField E]

theorem GlobalTheory.TrueGeo.CutModel.le_cutOrd_iff (hS : (cutSet Y E w c).Nonempty) (Δ : Y.Dv) {f : Y.Fn} (hf : f ≠ 0)
    (hr : ∀ y ∈ cutSet Y E w c, Δ.RegularAt (below y.1) f) (a : ℕ) :
    a ≤ cutOrd Y E w c Δ f ↔ ∀ y ∈ cutSet Y E w c,
      ∃ b ∈ IsLocalRing.maximalIdeal (Y.X.presheaf.stalk (below y.1)) ^ a,
        algebraMap _ Y.Fn b = f * (eqn Δ (below y.1) : Y.Fn) := by sorry
