-- Prove2me | Theorems.hex_c1.hex_8f.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hw__7470850dd84f
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hw__7470850dd84f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:26.176136+00:00
-- url     : https://prove2.me/theorems/c18fd5a1-0073-59ae-b8c2-329ca1291e8e
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hw  7470850dd84f: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hw  7470850dd84f
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hw  7470850dd84f construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map hw  7470850dd84f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L411-L413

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
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hw__7470850dd84f {n : ℕ} (ν : Fin n → ℕ) : map f (hw A le_rfl ν) = hw B le_rfl ν := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«map_hw'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hw__7470850dd84f
