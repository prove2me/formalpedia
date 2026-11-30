-- Prove2me | Theorems.hex_ac.hex_65.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_unique
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.off_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:26.641468+00:00
-- url     : https://prove2.me/theorems/ac654dc8-dffe-4675-9371-ca5846806911
-- title:
--   SX: off unique
-- statement:
--   The SX construction uses the off unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1565-L1566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1565-L1566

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}

theorem Formalism.FourierDecayAlt.P.NFx4.SX.off_unique {δ : ℕ → ℤ} {ρ σ σ' : M.Ty P} (h : Off δ ρ σ) (h' : Off δ ρ σ') : σ = σ' := by sorry
