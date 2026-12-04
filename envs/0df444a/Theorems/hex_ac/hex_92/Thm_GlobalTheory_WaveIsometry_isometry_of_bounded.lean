-- Prove2me | Theorems.hex_ac.hex_92.Thm_GlobalTheory_WaveIsometry_isometry_of_bounded
-- name    : GlobalTheory.WaveIsometry.isometry_of_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:20.097877+00:00
-- url     : https://prove2.me/theorems/ac92d315-a8ac-5b17-a00b-5a679c1d18f6
-- title:
--   Wave Isometry: isometry of bounded
-- statement:
--   The Wave Isometry construction uses the isometry of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometryOfBounded.lean#L17-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometryOfBounded.lean#L17-L95

import Mathlib
import Definitions.hex_c0.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismLevels
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_9f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaFinsetSumSmulOfXiExists
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometryOfBounded
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.WaveIsometry
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBFV

theorem GlobalTheory.WaveIsometry.isometry_of_bounded (hRad : JC.RadialModuleForm) (hP : P5.ThmPActualCpt) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (p : KB.Pl P Wp Wq) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter) (hw : KB.CutWord P p.l0 w) (s : ℂ)
    (x x' : Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (ε : ℝ) (hε : 0 < ε)
    (hx : ∀ e, JC.NiceCoef (p.T.bs j) ε (x e)) (hx' : ∀ e, JC.NiceCoef (p.T.bs j) ε (x' e))
    (hb : ∀ e, ∃ R, PBF.BSR R (x e)) (hb' : ∀ e, ∃ R, PBF.BSR R (x' e))
    (hbw : ∀ e, ∃ R, PBF.BSR R (KB.waveG (p.T.bs j) s w x' e)) :
    p.form j hj w (KB.waveG (p.T.bs j) s w x) (KB.waveG (p.T.bs j) s w x') = p.form j hj w x x' := by sorry
