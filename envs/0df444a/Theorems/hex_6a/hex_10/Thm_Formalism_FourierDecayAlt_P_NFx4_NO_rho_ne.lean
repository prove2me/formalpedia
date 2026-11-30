-- Prove2me | Theorems.hex_6a.hex_10.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_rho_ne
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.rho_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:02:58.367053+00:00
-- url     : https://prove2.me/theorems/6a101922-108f-4205-810e-064c46c4e48e
-- title:
--   NO: rho ne
-- statement:
--   The NO construction uses the rho ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L928-L932
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L928-L932

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.NFx4.NO.rho_ne (P : M.Par) (hP : P.OK) (π : M.Ty P) {i j : ℕ} (hi : i ∈ Finset.Icc 1 (P.k - 1))
    (hj : j ∈ Finset.Icc 1 (P.k - 1)) (hij : i ≠ j) : M.rho P π i ≠ M.rho P π j := by sorry
