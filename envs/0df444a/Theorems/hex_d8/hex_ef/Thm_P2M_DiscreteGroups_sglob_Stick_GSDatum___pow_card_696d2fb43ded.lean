-- Prove2me | Theorems.hex_d8.hex_ef.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_card_696d2fb43ded
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_card_696d2fb43ded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:27.905206+00:00
-- url     : https://prove2.me/theorems/d8efb2c3-9ba2-599d-b659-8d096797f553
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum   pow card 696d2fb43ded: P2 M Discrete Groups sglob Stick GSDatum   pow card 696d2fb43ded
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum   pow card 696d2fb43ded construction uses the P2 M Discrete Groups sglob Stick GSDatum   pow card 696d2fb43ded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L81-L84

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

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_card_696d2fb43ded : D.ω ^ (p ^ f - 1) = 1 := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«ω_pow_card» := P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_card_696d2fb43ded
