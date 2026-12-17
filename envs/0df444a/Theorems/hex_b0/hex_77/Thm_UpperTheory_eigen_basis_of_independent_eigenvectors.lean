-- Prove2me | Theorems.hex_b0.hex_77.Thm_UpperTheory_eigen_basis_of_independent_eigenvectors
-- name    : UpperTheory.eigen_basis_of_independent_eigenvectors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:44.383983+00:00
-- url     : https://prove2.me/theorems/b077f1df-6043-52c4-bc52-a35265582e95
-- title:
--   Upper Theory: eigen basis of independent eigenvectors
-- statement:
--   The Upper Theory construction uses the eigen basis of independent eigenvectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EigenBasisOfIndependentEigenvectors.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EigenBasisOfIndependentEigenvectors.lean#L11-L25

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_39.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenBasisOfIndependentEigenvectors
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare

theorem UpperTheory.eigen_basis_of_independent_eigenvectors :
    ∀ (K O : Type) [Field K] [CommRing O] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] (act : OAct O A) (χ : O →+* K) (m : ℕ) (x v : Fin m → (epsR K ⟶ A)), EigenvectorLieDegree.IsEigBasis act χ x → (∀ i, EigenvectorLieDegree.IsEigVec act χ (v i)) → Indep v → EigenvectorLieDegree.IsEigBasis act χ v := by sorry
