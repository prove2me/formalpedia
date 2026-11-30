-- Prove2me | Theorems.hex_8a.hex_ed.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_hvO
-- name    : Formalism.L2.PairingIndexBounds.Ent.rowAct_hvO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:02:02.78923+00:00
-- url     : https://prove2.me/theorems/8aed23b5-5e97-5540-a6da-023168dbae9f
-- title:
--   Ent: row Act hv O
-- statement:
--   The Ent construction uses the row Act hv O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean#L76-L91

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {K : Type} [CommRing K] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.rowAct_hvO (g gi : Matrix (Fin n) (Fin n) K) (hg : g * gi = 1) (x : Fin n → ℕ → K) (c : ℕ) (h : Fin c → ℕ) :
    rowAct K g (hvO (fun a i => C (x a i)) (yV K n) c h) = g.det ^ c • hvO (fun a i => C (mulC gi x a i)) (yV K n) c h := by sorry
