-- Prove2me | Theorems.hex_8c.hex_86.Thm_UpperTheory_V_Af_CuspFin_typePoly
-- name    : UpperTheory.V.Af.CuspFin.typePoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:06.31735+00:00
-- url     : https://prove2.me/theorems/8c86cca3-2ace-5921-ba18-0c9d2633d3d8
-- title:
--   Cusp Fin: type Poly
-- statement:
--   The Cusp Fin construction uses the type Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L133-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/TypePoly.lean#L133-L169

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_d6.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_TypePoly
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin

theorem UpperTheory.V.Af.CuspFin.typePoly : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (TR.Kinf F a) W) (ι : Type) [Fintype ι] (X : ι → TR.Lie F a), (∀ l i j, X l j i = -X l i j) → ∀ r : ℂ, ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧ ∀ φ : TR.Sm F a, (∀ g : GA F a, (fun k : TR.Kinf F a => (TR.cptRep F a k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) → Polynomial.aeval (r • ∑ l, TR.lie F a (X l) * TR.lie F a (X l)) q φ = 0 := by sorry
