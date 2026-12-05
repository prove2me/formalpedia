-- Prove2me | Theorems.hex_8d.hex_90.Thm_GlobalTheory_T_mem_heckeEig_of_image_moved_by_centre
-- name    : GlobalTheory.T.mem_heckeEig_of_image_moved_by_centre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:37:12.00245+00:00
-- url     : https://prove2.me/theorems/8d90e662-e2e9-595d-af8a-6a74bcfd7c76
-- title:
--   T: mem hecke Eig of image moved by centre
-- statement:
--   The T construction uses the mem hecke Eig of image moved by centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemHeckeEigOfImageMovedByCentreStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemHeckeEigOfImageMovedByCentreStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentre
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_heckeEig_of_image_moved_by_centre : ∀ (D : D7) (i : D.nd.Loc) (S : Sec D i), OnMtPreservesTypeV D → ∀ (c : MonoidAlgebra ℂ (G0g D.nd)) (x : D.nd.X i) (u w : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)), u ∈ heckeEig (D.nd.T i) (D.nd.act i) x → S.Φ w = D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c (S.Φ u) → w ∈ heckeEig (D.nd.T i) (D.nd.act i) x := by sorry
