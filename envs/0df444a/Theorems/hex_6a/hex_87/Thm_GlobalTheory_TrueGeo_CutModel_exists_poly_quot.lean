-- Prove2me | Theorems.hex_6a.hex_87.Thm_GlobalTheory_TrueGeo_CutModel_exists_poly_quot
-- name    : GlobalTheory.TrueGeo.CutModel.exists_poly_quot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:42:20.19571+00:00
-- url     : https://prove2.me/theorems/6a876b40-d52e-561c-a5d6-6db286f375d9
-- title:
--   Cut Model: exists poly quot
-- statement:
--   The Cut Model construction uses the exists poly quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L233-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L233-L254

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
variable (F) (N : ℕ)
omit [NumberField F]

theorem GlobalTheory.TrueGeo.CutModel.exists_poly_quot {F : Type} [Field F] (Y : Var F) {i : Fin (Y.N + 1)}
    (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i) {x : Y.X} (hx : Y.ι x ∈ chart F Y.N i)
    (a : Y.X.presheaf.stalk x) : ∃ p q : MvPolynomial (Fin (Y.N + 1)) F,
      UnitAt x (aeval (Y.coordFn hi) q) ∧
        algebraMap _ Y.Fn a * aeval (Y.coordFn hi) q = aeval (Y.coordFn hi) p := by sorry
