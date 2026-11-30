-- Prove2me | Theorems.hex_cb.hex_7e.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:24.073761+00:00
-- url     : https://prove2.me/theorems/cb7e4d58-3353-5317-adf4-f4f92bd8b6d8
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum   pow ne one 820a0b40ca5f: P2 M Discrete Groups sglob Stick GSDatum   pow ne one 820a0b40ca5f
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum   pow ne one 820a0b40ca5f construction uses the P2 M Discrete Groups sglob Stick GSDatum   pow ne one 820a0b40ca5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L86-L101

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) : D.ω ^ a ≠ 1 := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«ω_pow_ne_one» := P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f
