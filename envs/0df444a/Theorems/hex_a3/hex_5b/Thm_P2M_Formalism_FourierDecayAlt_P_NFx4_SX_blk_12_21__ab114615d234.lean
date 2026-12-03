-- Prove2me | Theorems.hex_a3.hex_5b.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:31.841307+00:00
-- url     : https://prove2.me/theorems/a35b3367-432d-5fd3-a53c-7a566bcb5a08
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX blk 12 21  ab114615d234: P2 M Formalism Fourier Decay Alt P NFx4 SX blk 12 21  ab114615d234
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX blk 12 21  ab114615d234 construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX blk 12 21  ab114615d234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2672-L2690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2672-L2690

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

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234 (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ u 0 1 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xC P ρ u * M.xC P ρ v) • (d.L.GG * d.L.m0 u * d.L.GG * d.L.l0 v * Pj d.κ ρ) +
      (∑ m ∈ Icc 1 (P.k - 1), M.xEx P {m} ρ u * M.xEx P {m} ρ v * ((M.Nrm P m ρ : ℝ) : ℂ)) • Pj d.κ ρ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«blk_12_21'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234
