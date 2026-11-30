-- Prove2me | Theorems.hex_c0.hex_7d.Thm_Formalism_FourierDecayAlt_P_PBI_prW_perp0
-- name    : Formalism.FourierDecayAlt.P.PBI.prW_perp0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:00.467829+00:00
-- url     : https://prove2.me/theorems/c07dd414-fe8e-4ac1-9ea7-ef704647445e
-- title:
--   PBI: pr W perp0
-- statement:
--   The PBI construction uses the pr W perp0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DframeCommute.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DframeCommute.lean#L19-L21

import Definitions.hex_d4.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GenCapRepIntertwine
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBI.prW_perp0 (hr : r = 0) (z v : Fin (2 * r + k + 1) → ℂ) (hvz : herm (Hpk k r) v z = 0) :
    D.prW k r z v = v := by sorry
