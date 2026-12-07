-- Prove2me | Theorems.hex_cd.hex_cb.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_hAd_add_right
-- name    : GlobalTheory.ThK.LemF.QuotInv.StabCoord.hAd_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:58.291487+00:00
-- url     : https://prove2.me/theorems/cdcb8acb-75f0-5d5e-adcd-ed2b488642bc
-- title:
--   Stab Coord: h Ad add right
-- statement:
--   The Stab Coord construction uses the h Ad add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L30-L33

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

theorem GlobalTheory.ThK.LemF.QuotInv.StabCoord.hAd_add_right (z w w' : Fin n → AE F E) : hAd σ J z (w + w') = hAd σ J z w + hAd σ J z w' := by sorry
