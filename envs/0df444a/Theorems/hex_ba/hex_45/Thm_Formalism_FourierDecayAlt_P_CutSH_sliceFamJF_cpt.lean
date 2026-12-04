-- Prove2me | Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_CutSH_sliceFamJF_cpt
-- name    : Formalism.FourierDecayAlt.P.CutSH.sliceFamJF_cpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:46.339715+00:00
-- url     : https://prove2.me/theorems/ba456870-b965-50df-aa6f-fe90e1627d76
-- title:
--   Cut SH: slice Fam JF cpt
-- statement:
--   The Cut SH construction uses the slice Fam JF cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSliceFamJF.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSliceFamJF.lean#L17-L27

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_7d.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSliceFamJF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH

theorem Formalism.FourierDecayAlt.P.CutSH.sliceFamJF_cpt {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (j : ℕ)
    (Bs : B.RealPlaceData P.k (P.r - j) Wp Wq) (F : B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (hF : JFOKCpt (JC.parLev P j) Bs.z Bs.z' F) : KB.CptCoef Bs F := by sorry
