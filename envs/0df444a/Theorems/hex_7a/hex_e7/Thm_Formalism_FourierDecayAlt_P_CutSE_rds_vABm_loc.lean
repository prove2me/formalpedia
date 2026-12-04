-- Prove2me | Theorems.hex_7a.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_vABm_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_vABm_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:22:48.076476+00:00
-- url     : https://prove2.me/theorems/7ae7e886-2750-57a6-b2dc-3f92d0dbc87f
-- title:
--   Cut SE: rds v ABm loc
-- statement:
--   The Cut SE construction uses the rds v ABm loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSALoc.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSALoc.lean#L26-L40

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_f3.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSALoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutSE.rds_vABm_loc (Y : ℂ) : ∀ (i : ℕ) (f₁ f₂ : (Fin r → ℂ) → E), (∀ c ∈ OmX r, f₁ c = f₂ c) →
    ∀ c ∈ OmX r, (CutMP.vABm r Y i).1 f₁ c = (CutMP.vABm r Y i).1 f₂ c ∧
      (CutMP.vABm r Y i).2 f₁ c = (CutMP.vABm r Y i).2 f₂ c
  := by sorry
