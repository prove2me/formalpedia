-- Prove2me | Theorems.hex_db.hex_42.Thm_Formalism_FourierDecayAlt_P_S3dx6_mem_DD
-- name    : Formalism.FourierDecayAlt.P.S3dx6.mem_DD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:32:00.828819+00:00
-- url     : https://prove2.me/theorems/db427735-2242-5431-b1fb-b5a26df05a22
-- title:
--   S3dx6: mem DD
-- statement:
--   The S3dx6 construction uses the mem DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FdegOfSchur.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FdegOfSchur.lean#L17-L18

import Definitions.hex_98.hex_7d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx6.mem_DD {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Mx k r → (H →L[ℂ] H)) (w0 : H)
    {t : Mx k r} (ht : t ∈ UH (Hpk k r)) : σ t w0 ∈ DDsp σ w0 := by sorry
