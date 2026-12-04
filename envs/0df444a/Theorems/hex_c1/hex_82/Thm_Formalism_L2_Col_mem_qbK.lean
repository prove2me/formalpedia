-- Prove2me | Theorems.hex_c1.hex_82.Thm_Formalism_L2_Col_mem_qbK
-- name    : Formalism.L2.Col.mem_qbK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:17.409505+00:00
-- url     : https://prove2.me/theorems/c182c001-e880-5fb6-ba2f-07580f485a3b
-- title:
--   Col: mem qb K
-- statement:
--   The Col construction uses the mem qb K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQGrp.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQGrp.lean#L84-L85

import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

theorem Formalism.L2.Col.mem_qbK {c : Kv} {k : GL (Fin n) Kv} : k ∈ qbK c ↔ qbInt (k : Matrix (Fin n) (Fin n) Kv) ∧
    qbInt ((k⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) ∧ qbDiv c ((k : Matrix (Fin n) (Fin n) Kv) - 1) := by sorry
