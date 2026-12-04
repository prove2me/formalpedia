-- Prove2me | Theorems.hex_5b.hex_25.Thm_P2M_Formalism_BasicNotions_Examples__hcWord_letter_9f0b32e135f2
-- name    : P2M_Formalism_BasicNotions_Examples__hcWord_letter_9f0b32e135f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:41.472655+00:00
-- url     : https://prove2.me/theorems/5b257e1d-4cdb-5b3b-b32a-233c6b6b4546
-- title:
--   P2 M Formalism Basic Notions Examples  hc Word letter 9f0b32e135f2: P2 M Formalism Basic Notions Examples  hc Word letter 9f0b32e135f2
-- statement:
--   The P2 M Formalism Basic Notions Examples  hc Word letter 9f0b32e135f2 construction uses the P2 M Formalism Basic Notions Examples  hc Word letter 9f0b32e135f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/CodeRecordDiscriminantLevel.lean#L445-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/CodeRecordDiscriminantLevel.lean#L445-L449

import Definitions.hex_90.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwistRecordRowDimensionZero
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
variable {R : Ranks} (h : HCParam R) (n : ℕ)
  (hgap : ∀ (l : ℕ) (hl : l + 1 < R.k - 1), h.v ⟨l, by omega⟩ - h.v ⟨l + 1, hl⟩ = 4 * (n : ℚ))
  (hlet : ∀ (l : ℕ) (hl : l < R.k - 2), h.u ⟨l + 1, by omega⟩ = h.v ⟨l, by omega⟩ - 1 / 2)
  (hn : 0 < n) (a : Fin (R.k - 2) → Bool)

theorem P2M_Formalism_BasicNotions_Examples__hcWord_letter_9f0b32e135f2 (l : ℕ) (hl : l < R.k - 2) :
    (hcWord h n hgap hlet hn a).u ⟨l + 1, by omega⟩ =
      (hcWord h n hgap hlet hn a).v ⟨l, by omega⟩ - 1 / 2 - (if a ⟨l, hl⟩ then (n : ℚ) else 0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«hcWord_letter» := P2M_Formalism_BasicNotions_Examples__hcWord_letter_9f0b32e135f2
