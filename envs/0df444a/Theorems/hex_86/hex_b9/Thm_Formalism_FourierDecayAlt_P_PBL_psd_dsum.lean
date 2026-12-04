-- Prove2me | Theorems.hex_86.hex_b9.Thm_Formalism_FourierDecayAlt_P_PBL_psd_dsum
-- name    : Formalism.FourierDecayAlt.P.PBL.psd_dsum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:50.328018+00:00
-- url     : https://prove2.me/theorems/86b9c8d3-bddf-5998-be6e-0a81646d047f
-- title:
--   PBL: psd dsum
-- statement:
--   The PBL construction uses the psd dsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LamSumPos.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LamSumPos.lean#L49-L58

import Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem Formalism.FourierDecayAlt.P.PBL.psd_dsum {Ea R : Type} [Fintype Ea] [Fintype R] (Y : Finset α) (d : Ea → R → ℝ) (hd : ∀ e ρ, 0 ≤ d e ρ)
    (V : Ea → R → α → H) : TB.PSDOn Y (fun P Q => ∑ e, ∑ ρ, (d e ρ : ℂ) * gramH (V e ρ) P Q) := by sorry
