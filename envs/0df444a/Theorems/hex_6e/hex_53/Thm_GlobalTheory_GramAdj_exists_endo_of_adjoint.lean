-- Prove2me | Theorems.hex_6e.hex_53.Thm_GlobalTheory_GramAdj_exists_endo_of_adjoint
-- name    : GlobalTheory.GramAdj.exists_endo_of_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:57:58.402487+00:00
-- url     : https://prove2.me/theorems/6e53918e-2a66-5bc6-9ae6-eba21e01025d
-- title:
--   Gram Adj: exists endo of adjoint
-- statement:
--   The Gram Adj construction uses the exists endo of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearEndomorphismOfConjugateAdjointForm.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearEndomorphismOfConjugateAdjointForm.lean#L8-L29

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEndomorphismOfConjugateAdjointForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.GramAdj

theorem GlobalTheory.GramAdj.exists_endo_of_adjoint :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (β : D.La → D.La → ℤ), (∀ x y z, β (x + y) z = β x z + β y z) → (∀ x y z, β x (y + z) = β x y + β x z) → (∀ (s : 𝓞 E) x y, β (s • x) y = β x (H.bar s • y)) → ∃ γ : D.La →+ D.La, (∀ (s : 𝓞 E) x, γ (s • x) = s • γ x) ∧ ∀ x y, β x y = D.EF (γ x) y := by sorry
