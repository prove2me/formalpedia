-- Prove2me | Theorems.hex_b8.hex_98.Thm_UpperTheory_homAcyclic_mappingCone_chains_of_homAcyclic_free
-- name    : UpperTheory.homAcyclic_mappingCone_chains_of_homAcyclic_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:35.393162+00:00
-- url     : https://prove2.me/theorems/b8989ef4-78de-5934-8101-dccd590de5c6
-- title:
--   Upper Theory: hom Acyclic mapping Cone chains of hom Acyclic free
-- statement:
--   The Upper Theory construction uses the hom Acyclic mapping Cone chains of hom Acyclic free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicMappingConeChainsOfHomAcyclicFree.lean#L95-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicMappingConeChainsOfHomAcyclicFree.lean#L95-L117

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_6e.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijective
import Definitions.hex_3e.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicMappingConeChainsOfHomAcyclicFree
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
variable {B : Scheme.{0}}

theorem UpperTheory.homAcyclic_mappingCone_chains_of_homAcyclic_free :
    ∀ (q : ℕ) {B : Scheme.{0}} {G₁ G₂ : B.Etale ⥤ Scheme.{0}} (F : G₁ ⟶ G₂), Good (G₁ ⋙ yoneda ⋙ free (ZMod q)) → Good (G₂ ⋙ yoneda ⋙ free (ZMod q)) → (∀ n : ℤ, Good (coneF F q ⋙ HomologicalComplex.eval _ _ n)) ∧ ∀ (U : B.Etale) (n : ℤ), 0 < n → IsZero (((coneF F q).obj U).X n) := by sorry
