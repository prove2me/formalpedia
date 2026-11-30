-- Prove2me | Theorems.hex_6d.hex_c8.Thm_Formalism_FourierDecayAlt_P_TLA_L1_plus_id
-- name    : Formalism.FourierDecayAlt.P.TLA.L1.plus_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:00:56.655086+00:00
-- url     : https://prove2.me/theorems/6dc88b52-2974-5c54-99f1-151ce4e2cb3e
-- title:
--   L1: plus id
-- statement:
--   The L1 construction uses the plus id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L164-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L164-L182

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.L1.plus_id {R : Type*} [Ring R] (e00 e01 e11 K T l0m E x xi lz m01 : R) (h01 : e00 + e11 = 1)
    (k0 : K * e00 = e00 * K) (k1 : K * e01 = e01 * K) (k3 : K * e11 = e11 * K) (t0 : T * e00 = e00 * T)
    (hxi : xi * x = 1) (hl : xi * l0m = l0m * xi) (hk : xi * K = K * xi) :
    l0m + K * (e00 * (E - (xi * E * x - E) + T) + e01 * m01 + e11 * (xi * E * x)) - lz =
      (l0m + K * E - lz) + (K * T * e00 + K * (e01 * m01) +
        (e11 - e00) * (xi * (lz * x - x * lz) + xi * (l0m + K * E - lz) * x - (l0m + K * E - lz))) := by sorry
