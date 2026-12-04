-- Prove2me | Theorems.hex_bf.hex_67.Thm_GlobalTheory_HolDict_ShortVec_exists_place_large
-- name    : GlobalTheory.HolDict.ShortVec.exists_place_large
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:29:53.673468+00:00
-- url     : https://prove2.me/theorems/bf67b8cf-b7a3-5583-a4ef-90b90f351914
-- title:
--   Short Vec: exists place large
-- statement:
--   The Short Vec construction uses the exists place large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L187-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L187-L208

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem GlobalTheory.HolDict.ShortVec.exists_place_large (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (w : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : GA D V) (x : D.host.E) (i : Fin V.rank), x ≠ 0 →
      (1 : Af D.host.F) ⊗ₜ[D.host.F] x = ∑ j, finMat D.sp.cm.sig V.gram g i j * w j →
      ∃ τ, 1 ≤ C * height θ V g * ‖tauE D τ x‖ := by sorry
