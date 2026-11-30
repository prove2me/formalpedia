-- Prove2me | Theorems.hex_ae.hex_d0.Thm_Formalism_FourierDecayAlt_P_PBM_orbit_split
-- name    : Formalism.FourierDecayAlt.P.PBM.orbit_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:06.345396+00:00
-- url     : https://prove2.me/theorems/aed07171-f04d-5f66-8d3b-78def162c316
-- title:
--   PBM: orbit split
-- statement:
--   The PBM construction uses the orbit split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlkUUMapMuPRn.lean#L168-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlkUUMapMuPRn.lean#L168-L176

import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.orbit_split {w0 : Equiv.Perm (Fin r)} {d0 : Fin r → ℂ} (hd0 : ∀ a, d0 a ≠ 0) (x0 : C2.Lstidx w0 → ℂ)
    (y2 : C2.LPidx w0 → ℂ) (V' : G.UT r → ℂ) :
    (G.upper (StabilizerDisintegration.UC.fSp w0 (x0, y2)))ᴴ * C2.monoP w0 d0 * G.upper V' =
      StabilizerDisintegration.lowP w0 y2 * C2.monoP w0 d0 *
        G.upper (StabilizerDisintegration.utc ((C2.monoP w0 d0)⁻¹ * StabilizerDisintegration.lowS w0 x0 * C2.monoP w0 d0 * G.upper V')) := by sorry
