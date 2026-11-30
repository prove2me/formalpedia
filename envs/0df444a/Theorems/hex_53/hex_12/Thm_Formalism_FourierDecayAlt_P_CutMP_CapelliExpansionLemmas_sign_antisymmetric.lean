-- Prove2me | Theorems.hex_53.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_sign_antisymmetric
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.sign_antisymmetric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:39.739636+00:00
-- url     : https://prove2.me/theorems/531285cd-480d-5307-9bdb-1eb88f3681a8
-- title:
--   Capelli Expansion Lemmas: sign antisymmetric
-- statement:
--   The Capelli Expansion Lemmas construction uses the sign antisymmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L63-L66

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.sign_antisymmetric {m : ℕ} {a b : Fin m} (h : a ≠ b) : sg2 a b = -sg2 b a := by sorry
