-- Prove2me | Theorems.hex_8f.hex_7f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_mulVec_sum__a839ec24e267
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_mulVec_sum__a839ec24e267
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:42:49.388125+00:00
-- url     : https://prove2.me/theorems/8f7fd0e5-0b30-5469-a715-4865a5f06ad3
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Jf S Sym mul Vec sum  a839ec24e267: P2 M Formalism Fourier Decay Alt P Cut MP Jf S Sym mul Vec sum  a839ec24e267
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Jf S Sym mul Vec sum  a839ec24e267 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Jf S Sym mul Vec sum  a839ec24e267 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L27-L29

import Definitions.hex_57.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolW
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_mulVec_sum__a839ec24e267 {ι : Type*} (s : Finset ι) (g : B.Mat k r) (f : ι → Fin (2 * r + k + 1) → ℂ) :
    g *ᵥ (∑ j ∈ s, f j) = ∑ j ∈ s, g *ᵥ f j := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JfS».«Sym».«mulVec_sum'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_mulVec_sum__a839ec24e267
