-- Prove2me | Theorems.hex_9d.hex_af.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_comm
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.blk_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:50:19.987711+00:00
-- url     : https://prove2.me/theorems/9daf189a-21f6-4648-866d-a6fe606c9883
-- title:
--   SX: blk comm
-- statement:
--   The SX construction uses the blk comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2361-L2395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2361-L2395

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
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ ρ'' : M.Ty P} (hσ : Off (ee l + ee j) ρ ρ'')
include hl hj hjl hσ

theorem Formalism.FourierDecayAlt.P.NFx4.SX.blk_comm {τl τj : M.Ty P} (hτl : M.Up P l ρ τl) (hτj : M.Up P j ρ τj) (u v : ℂ) :
    Pj d.κ ρ'' * (d.QQ u 1 0 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xEx P {l} ρ v * M.xEx P {j} τl u) • (Pj d.κ ρ'' * (d.SS j * d.SS l) * Pj d.κ ρ) +
      (M.xEx P {j} ρ v * M.xEx P {l} τj u) • (Pj d.κ ρ'' * (d.SS l * d.SS j) * Pj d.κ ρ) := by sorry
