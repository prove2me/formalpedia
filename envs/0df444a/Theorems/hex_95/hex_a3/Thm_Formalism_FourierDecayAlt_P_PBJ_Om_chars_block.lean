-- Prove2me | Theorems.hex_95.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_chars_block
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.chars_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:04.941126+00:00
-- url     : https://prove2.me/theorems/95a34ad3-949f-5a11-a594-4e28f9cfe54d
-- title:
--   Om: chars block
-- statement:
--   The Om construction uses the chars block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L178-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L178-L198

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.chars_block (β : ℂ) (n : ℕ) (a : Fin 1 → Fin n → ℂ) (b : Fin n → Fin 1 → ℂ) (u : G.UT n → ℂ) :
    G.psi β (U.supS (G.upper u) + U.cornerA a + U.cornerB b) =
      G.psi β (G.subSum (G.lowRow (a 0))) *
        G.psi β (G.superSum (G.blk (G.upper u) (G.upper u *ᵥ fun i => b i 0) 0 1)) := by sorry
