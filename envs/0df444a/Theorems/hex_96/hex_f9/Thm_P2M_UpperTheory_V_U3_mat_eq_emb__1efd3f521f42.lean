-- Prove2me | Theorems.hex_96.hex_f9.Thm_P2M_UpperTheory_V_U3_mat_eq_emb__1efd3f521f42
-- name    : P2M_UpperTheory_V_U3_mat_eq_emb__1efd3f521f42
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:12.983392+00:00
-- url     : https://prove2.me/theorems/96f95fe9-2b69-5c92-9abe-ef46489ca840
-- title:
--   P2 M Upper Theory V U3 mat eq emb  1efd3f521f42: P2 M Upper Theory V U3 mat eq emb  1efd3f521f42
-- statement:
--   The P2 M Upper Theory V U3 mat eq emb  1efd3f521f42 construction uses the P2 M Upper Theory V U3 mat eq emb  1efd3f521f42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L39-L42

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg

theorem P2M_UpperTheory_V_U3_mat_eq_emb__1efd3f521f42 {m : ℕ} {R : Type*} [CommRing R] (x : GG m R) (a b : Fin m) :
    x.mat a b = emb x (.inl a) (.inl b) + emb x (.inl a) (.inr b) := by sorry

alias «UpperTheory».«V».«U3».«mat_eq_emb'» := P2M_UpperTheory_V_U3_mat_eq_emb__1efd3f521f42
