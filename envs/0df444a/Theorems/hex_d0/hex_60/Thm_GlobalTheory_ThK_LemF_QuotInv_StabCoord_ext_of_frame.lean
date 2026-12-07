-- Prove2me | Theorems.hex_d0.hex_60.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_ext_of_frame
-- name    : GlobalTheory.ThK.LemF.QuotInv.StabCoord.ext_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:42.844496+00:00
-- url     : https://prove2.me/theorems/d060dc19-764a-5777-a90c-24528afd72ae
-- title:
--   Stab Coord: ext of frame
-- statement:
--   The Stab Coord construction uses the ext of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L107-L114

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable {R : Type} [Zero R] {ev : AF F → R}

theorem GlobalTheory.ThK.LemF.QuotInv.StabCoord.ext_of_frame {m : ℕ} {X Y : Fin n → AE F E} {I : Matrix (Fin n) (Fin m) (AE F E)}
    {P : Matrix (Fin m) (Fin n) (AE F E)} (hP : ∀ z, z = hAd σ J z Y • X + I *ᵥ (P *ᵥ z) + hAd σ J z X • Y)
    {A B : Matrix (Fin n) (Fin n) (AE F E)} (hX : A *ᵥ X = B *ᵥ X) (hY : A *ᵥ Y = B *ᵥ Y) (hI : A * I = B * I) :
    A = B := by sorry
