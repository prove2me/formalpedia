-- Prove2me | Theorems.hex_da.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBF_pic_of_cptClause
-- name    : Formalism.FourierDecayAlt.P.PBF.pic_of_cptClause
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:10.036494+00:00
-- url     : https://prove2.me/theorems/dabcc5e6-cf9d-533a-8612-2ef1f80dd794
-- title:
--   PBF: pic of cpt Clause
-- statement:
--   The PBF construction uses the pic of cpt Clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MemLevelZeroOfMemGroup.lean#L88-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MemLevelZeroOfMemGroup.lean#L88-L111

import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
open scoped ComplexConjugate ComplexOrder
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBF.pic_of_cptClause (D : RealPlaceData k r Wp Wq) {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
    (K0 : Submodule ℂ (RadSp k r D.z D.z' π π'))
    (hJc : ∀ (F : Mx k r → (Wq →L[ℂ] Wp)) (ε : ℝ), 0 < ε → (∀ (A' : ℝ) (m' : ℕ), InCC A' m' F) →
      HasCompactSupport F → (∀ g ∈ GV k r, F g ≠ 0 → ε ≤ Gf k r D.z D.z' g) →
      ∃ Φ ∈ K0, ∀ x ∈ DomR k r D.z D.z', (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = resG k r (Fin.last r) (JF D F) x.1 x.2)
    {F : Mat k r → (Wq →L[ℂ] Wp)} {ε : ℝ} (hε : 0 < ε) (hF : JC.NiceCoef D ε F) {R : ℝ} (hR : BSR R F) :
    ∃ Φ ∈ K0, ∀ x ∈ DomR k r D.z D.z', (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = resG k r (Fin.last r) (JF D F) x.1 x.2 := by sorry
