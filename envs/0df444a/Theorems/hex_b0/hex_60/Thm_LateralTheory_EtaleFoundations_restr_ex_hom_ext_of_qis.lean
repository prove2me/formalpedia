-- Prove2me | Theorems.hex_b0.hex_60.Thm_LateralTheory_EtaleFoundations_restr_ex_hom_ext_of_qis
-- name    : LateralTheory.EtaleFoundations.restr_ex_hom_ext_of_qis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:40.089164+00:00
-- url     : https://prove2.me/theorems/b060896a-e72d-5023-b6b9-0ffa74e2a237
-- title:
--   Etale Foundations: restr ex hom ext of qis
-- statement:
--   The Etale Foundations construction uses the restr ex hom ext of qis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsResolutionHomExistsOfEx.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsResolutionHomExistsOfEx.lean#L12-L23

import Definitions.hex_90.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsInjectiveResolutionHomE
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.restr_ex_hom_ext_of_qis {C : Type*} [Category C] [Abelian C] {K K' L : CochainComplex C ℤ}
    [L.IsKInjective] (s : K ⟶ K') [QuasiIso s] (f : K ⟶ L) :
    ∃ g : K' ⟶ L, Nonempty (Homotopy (s ≫ g) f) := by sorry
