-- Prove2me | Theorems.hex_a1.hex_a7.Thm_Formalism_FourierDecayAlt_P_FinRangeListSplitting_first_basis_vector_isRadial_slice
-- name    : Formalism.FourierDecayAlt.P.FinRangeListSplitting.first_basis_vector_isRadial_slice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:24.459401+00:00
-- url     : https://prove2.me/theorems/a1a7ed16-cffc-54ec-82d6-093f9f596109
-- title:
--   Fin Range List Splitting: first basis vector is Radial slice
-- statement:
--   The Fin Range List Splitting construction uses the first basis vector is Radial slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstBasisVectorIsRadialSlice.lean#L185-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstBasisVectorIsRadialSlice.lean#L185-L200

import Definitions.hex_cb.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastMIotaSelf
import Definitions.hex_97.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadPictureEmptyWord
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FinRangeListSplitting
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.FinRangeListSplitting.first_basis_vector_isRadial_slice (P : M.Par) (p : KB.Pl P Wp Wq) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter)
    (ΦG : Q.RadSp P.k P.r p.T.base.z p.T.base.z' p.T.base.π p.T.base.π') (hΦG : Top.IsRadOf P p.T.base ΦG G)
    (e : Wd.Ix (Fin w.length)) :
    Top.IsRadOf (JC.parLev P 0) (p.T.bs 0) (Top.firstStateVector ΦG e) (KB.slv p.T G 0 (Nat.zero_le _) w [] rfl e) := by sorry
