-- Prove2me | Theorems.hex_5b.hex_a8.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_fockR_smul__6f07c8d0b4ca
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_fockR_smul__6f07c8d0b4ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:34.079174+00:00
-- url     : https://prove2.me/theorems/5ba853d3-3523-5b08-9867-0fac222abb5f
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing fock R smul  6f07c8d0b4ca: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing fock R smul  6f07c8d0b4ca
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing fock R smul  6f07c8d0b4ca construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing fock R smul  6f07c8d0b4ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L371-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L371-L372

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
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
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_fockR_smul__6f07c8d0b4ca {σ R : Type} [CommRing R] (a : R) (f g : MvPolynomial σ R) : fockR (a • f) g = a * fockR f g := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«fockR_smul'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_fockR_smul__6f07c8d0b4ca
