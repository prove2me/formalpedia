-- Prove2me | Theorems.hex_52.hex_84.Thm_P2M_GlobalTheory_TrueGeo_CutModel_ptOf___bf04eb32bf07
-- name    : P2M_GlobalTheory_TrueGeo_CutModel_ptOf___bf04eb32bf07
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:42:13.332517+00:00
-- url     : https://prove2.me/theorems/5284872e-03d7-5171-b8be-1289c13ef8c2
-- title:
--   P2 M Global Theory True Geo Cut Model pt Of   bf04eb32bf07: P2 M Global Theory True Geo Cut Model pt Of   bf04eb32bf07
-- statement:
--   The P2 M Global Theory True Geo Cut Model pt Of   bf04eb32bf07 construction uses the P2 M Global Theory True Geo Cut Model pt Of   bf04eb32bf07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L171-L174

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_TrueGeo_CutModel_ptOf___bf04eb32bf07 (v : Fin (N + 1) → AlgebraicClosure E) (hv : v ≠ 0) : (ptOf F E N v hv).1 ≫ (proj F N).ι =
    pt ((algebraMap E (AlgebraicClosure E)).comp (algebraMap F E)) v (span_range_eq_top_iff_ne_zero.2 hv) := by sorry

alias «GlobalTheory».«TrueGeo».«CutModel».«ptOf_ι» := P2M_GlobalTheory_TrueGeo_CutModel_ptOf___bf04eb32bf07
