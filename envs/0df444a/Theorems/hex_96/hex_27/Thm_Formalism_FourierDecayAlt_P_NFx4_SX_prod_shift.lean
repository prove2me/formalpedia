-- Prove2me | Theorems.hex_96.hex_27.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_prod_shift
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.prod_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:59.128054+00:00
-- url     : https://prove2.me/theorems/96270082-d1a9-5b6e-a9d7-3f3f19e663dc
-- title:
--   SX: prod shift
-- statement:
--   The SX construction uses the prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2188-L2193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2188-L2193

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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.prod_shift {l j : ℕ} {τ π : M.Ty P} (h : ∀ i ∈ Icc 1 (P.k - 1), i ≠ l → i ≠ j → M.rho P π i = M.rho P τ i)
    (Y : ℂ) : ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (Y + (M.rho P π i : ℂ)) =
      ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (Y + (M.rho P τ i : ℂ)) := by sorry
