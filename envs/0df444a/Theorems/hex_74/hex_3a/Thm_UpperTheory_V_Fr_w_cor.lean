-- Prove2me | Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Fr_w_cor
-- name    : UpperTheory.V.Fr.w_cor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:49:36.345083+00:00
-- url     : https://prove2.me/theorems/743a82c0-f4c8-5c63-be30-4cb458f9db4d
-- title:
--   Fr: w cor
-- statement:
--   The Fr construction uses the w cor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/CornerUnits.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/CornerUnits.lean#L17-L18

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_fe.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CornerUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} {K : Type} [CommRing K]

theorem UpperTheory.V.Fr.w_cor (i : Fin 2) : w 3 (cor i) = w 2 i := by sorry
