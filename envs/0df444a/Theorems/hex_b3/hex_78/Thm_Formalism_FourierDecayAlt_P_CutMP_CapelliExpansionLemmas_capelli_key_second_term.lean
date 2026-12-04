-- Prove2me | Theorems.hex_b3.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_capelli_key_second_term
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.capelli_key_second_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:31.978488+00:00
-- url     : https://prove2.me/theorems/b3787eb8-7863-560e-aeb1-6481406ba414
-- title:
--   Capelli Expansion Lemmas: capelli key second term
-- statement:
--   The Capelli Expansion Lemmas construction uses the capelli key second term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L188-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepALevel.lean#L188-L210

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.capelli_key_second_term (s t : Fin (mdim k r l.succ)) (w x : Fin (mdim k r l.succ - 1)) (u : ℂ) :
    ((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * xbv k r z' l.succ s) •
      (mulB E l.succ (ho1 l hD) (aY z l.succ t) *
        (((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
          (scaledRowVectorOperator E l hD z (skip1 s w) * mB E l.succ (ho1 l hD) (skip1 s ∘ skip1 w) (skip1 t ∘ skip1 x) u *
            (xv k r z' l.succ (skip1 t x) • 1)))) =
      mulB E l.succ (ho1 l hD) (aCi k l) *
        ((((sg2 s (skip1 s w) * sg2 t (skip1 t x) : ℤ) : ℂ) * xbv k r z' l.succ s * xv k r z' l.succ (skip1 t x)) •
          (mulB E l.succ (ho1 l hD) (aYb z l.succ (skip1 s w)) *
            (mulB E l.succ (ho1 l hD) (aY z l.succ t) * mB E l.succ (ho1 l hD) (skip1 s ∘ skip1 w) (skip1 t ∘ skip1 x) u))) := by sorry
