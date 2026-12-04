-- Prove2me | Theorems.hex_56.hex_86.Thm_GlobalTheory_EigBasisExist_exists_eigBasis_of_lieMult
-- name    : GlobalTheory.EigBasisExist.exists_eigBasis_of_lieMult
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:22.3993+00:00
-- url     : https://prove2.me/theorems/56865849-030a-55b3-b01f-63de45bf7e30
-- title:
--   Eig Basis Exist: exists eig Basis of lie Mult
-- statement:
--   The Eig Basis Exist construction uses the exists eig Basis of lie Mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisSignatureExists.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisSignatureExists.lean#L12-L26

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_88.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisSignatureExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
open GlobalTheory GlobalTheory.EigBasisExist

theorem GlobalTheory.EigBasisExist.exists_eigBasis_of_lieMult {k O : Type} [Field k] [CommRing O] {G : Over (Sp k)} [GrpObj G] [IsCommMonObj G]
    (act : OAct O G) (χ : O →+* k) {n : ℕ} (h : LieMult act (𝟙 (Sp k)) χ n) :
    ∃ x : Fin n → (epsR k ⟶ G), EigenvectorLieDegree.IsEigBasis act χ x := by sorry
