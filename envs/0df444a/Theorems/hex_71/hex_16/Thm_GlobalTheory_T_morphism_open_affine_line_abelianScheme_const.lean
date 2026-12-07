-- Prove2me | Theorems.hex_71.hex_16.Thm_GlobalTheory_T_morphism_open_affine_line_abelianScheme_const
-- name    : GlobalTheory.T.morphism_open_affine_line_abelianScheme_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:51:18.97506+00:00
-- url     : https://prove2.me/theorems/7116c149-b985-5362-9f9d-9e14d5bd0e35
-- title:
--   T: morphism open affine line abelian Scheme const
-- statement:
--   The T construction uses the morphism open affine line abelian Scheme const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismOpenAffineLineAbelianSchemeConstStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismOpenAffineLineAbelianSchemeConstStatement.lean#L11-L12

import Mathlib
import Definitions.hex_71.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismOpenAffineLineAbelianSchemeConst
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_68.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismOpenAffineLineAbelianSchemeConstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.morphism_open_affine_line_abelianScheme_const : ∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Sp k)) [GrpObj B], IsAbelianScheme B → ∀ (P : Polynomial k), P ≠ 0 → ∀ (u : Sp (Localization.Away P) ⟶ B.left) (a b : Localization.Away P →ₐ[k] k), u ≫ B.hom = spMap (algebraMap k (Localization.Away P)) → spMap a.toRingHom ≫ u = spMap b.toRingHom ≫ u := by sorry
