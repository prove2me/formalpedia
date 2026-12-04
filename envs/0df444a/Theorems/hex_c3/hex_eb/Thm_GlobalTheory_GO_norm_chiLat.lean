-- Prove2me | Theorems.hex_c3.hex_eb.Thm_GlobalTheory_GO_norm_chiLat
-- name    : GlobalTheory.GO.norm_chiLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:56.499806+00:00
-- url     : https://prove2.me/theorems/c3eb2528-9f75-5c7c-bfc3-d31d6271d5e3
-- title:
--   GO: norm chi Lat
-- statement:
--   The GO construction uses the norm chi Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NormMapOfFinOrder.lean#L66-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NormMapOfFinOrder.lean#L66-L91

import Mathlib
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLocCharUnit
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_59.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormMapOfFinOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker

theorem GlobalTheory.GO.norm_chiLat {D : D7} {X : Fields} {s : Seam D X} {χ : TaylorLogMetric.IdE D → ℂ} (hX : X.Ok) (hs : s.Ok) (hχ : TaylorLogMetric.IsChi D χ) {n : ℕ}
    {N : Submodule (𝓞 X.E) (Sp X.E n)} (hN : IsSdLat N) : ‖chiLat s χ n N‖ = 1 := by sorry
