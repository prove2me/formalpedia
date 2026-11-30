-- Prove2me | Theorems.hex_56.hex_63.Thm_Formalism_L2_SG_Pf_CarrierT_polynomial_le_decay_threshold
-- name    : Formalism.L2.SG.Pf.CarrierT.polynomial_le_decay_threshold
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:37.888234+00:00
-- url     : https://prove2.me/theorems/56631b10-f9ac-5b4e-9c6a-7d73cd5182ef
-- title:
--   Carrier T: polynomial le decay threshold
-- statement:
--   The Carrier T construction uses the polynomial le decay threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PolynomialLeDecayThreshold.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PolynomialLeDecayThreshold.lean#L9-L25

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT

theorem Formalism.L2.SG.Pf.CarrierT.polynomial_le_decay_threshold (r k i : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ k) (hi0 : 0 ≤ i) (hi : i ≤ r) :
    9 * (i + 1) * (127 * (r + 1) ^ 3 * (20 * (r + 1) * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 1) +
      20 * (r + 1) * (1 + 3 * (r + 1)) * i +
      (6 * i + 3 * (r + 1)) * (5 + 3 * (r + 1) * (20 * (r + 1) + 2) * (2 * r + k + 1) + 20 * (r + 1) * r) ≤
    25000 * (2 * r + k + 1) ^ 7 := by sorry
