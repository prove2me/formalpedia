-- Prove2me | Theorems.hex_b4.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_place_arith
-- name    : Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.place_arith
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:29:26.368897+00:00
-- url     : https://prove2.me/theorems/b4f9b111-129e-5ec0-b54a-8ab8fff2f20e
-- title:
--   Frame Unit Lemmas: place arith
-- statement:
--   The Frame Unit Lemmas construction uses the place arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L102-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L102-L125

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas

theorem Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.place_arith {n' : ℕ} (P : Fin n' → Prop) [DecidablePred P] (w e0 e1 c e M la : Fin n' → ℤ) (n n1 i : ℤ)
    (hE : ∀ s, ¬ P s → e s = e0 s + w s ∧ e1 s = -w s ∧ M s = la s + i * w s)
    (hO : ∀ s, P s → c s = w s - e0 s ∧ e1 s = e0 s) :
    (∑ s ∈ Finset.univ.filter (fun s => ¬ P s), la s + i * ∑ s ∈ Finset.univ.filter (fun s => P s), w s) +
      ((∑ s ∈ Finset.univ.filter (fun s => ¬ P s), w s - ∑ s ∈ Finset.univ.filter (fun s => P s), w s) * (-n) +
        -((∑ s ∈ Finset.univ.filter (fun s => ¬ P s), w s - ∑ s ∈ Finset.univ.filter (fun s => P s), w s) * (-n1))) +
      ∑ s, -(e0 s) * n + -(∑ s, -(e1 s) * (n1 + -i)) +
      ∑ s, (if P s then -(c s) * n + c s * (n1 + -i) else e s * n + -(M s)) = 0 := by sorry
