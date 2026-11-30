-- Prove2me | Theorems.hex_7c.hex_64.Thm_UpperTheory_totalHomPresheaf_isSheaf_injective_of_homAcyclic
-- name    : UpperTheory.totalHomPresheaf_isSheaf_injective_of_homAcyclic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:43.60541+00:00
-- url     : https://prove2.me/theorems/7c644874-b760-5cd5-8c0e-d23e356b36e3
-- title:
--   Upper Theory: total Hom Presheaf is Sheaf injective of hom Acyclic
-- statement:
--   The Upper Theory construction uses the total Hom Presheaf is Sheaf injective of hom Acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalHomPresheafIsSheafInjectiveOfHomAcyclic.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalHomPresheafIsSheafInjectiveOfHomAcyclic.lean#L77-L88

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_9e.hex_23.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomPresheafIsSheafInjectiveOfHomAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
noncomputable section
variable {B : Scheme.{0}} {q : ℕ}

theorem UpperTheory.totalHomPresheaf_isSheaf_injective_of_homAcyclic :
    ∀ (q : ℕ) {B : Scheme.{0}} (C : B.Etale ⥤ Cx (ZMod q)) (I : Cx (ZMod q)), (∀ p : ℤ, Good (C ⋙ HomologicalComplex.eval _ _ p)) → (∀ n, Injective (I.X n)) → ∀ n : ℤ, ∃ h : Presheaf.IsSheaf (EtTop B) (TP C I n), Injective (⟨TP C I n, h⟩ : SShv B q) := by sorry
