-- Prove2me | Theorems.hex_b7.hex_c0.Thm_Formalism_FourierDecayAlt_P_PBH_asm_lowV_lift
-- name    : Formalism.FourierDecayAlt.P.PBH.asm_lowV_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:50:11.555532+00:00
-- url     : https://prove2.me/theorems/b7c0d5c0-9985-542f-8afa-9fb0f5f1155b
-- title:
--   PBH: asm low V lift
-- statement:
--   The PBH construction uses the asm low V lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastMCastM.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastMCastM.lean#L51-L58

import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_95.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.asm_lowV_lift (a ρ m r : ℕ) (hm : 1 + ρ = m) (h1 : a + m = r) (h5 : a + 1 + ρ = a + (1 + ρ))
    (er : r = a + 1 + ρ) (zj : Fin (2 * m + k + 1) → ℂ) :
    U.lowV k a (1 + ρ) (D.castV h5 (D.castV er (D.castV h1 (liftVec k a m zj)))) = D.castV hm.symm zj := by sorry
