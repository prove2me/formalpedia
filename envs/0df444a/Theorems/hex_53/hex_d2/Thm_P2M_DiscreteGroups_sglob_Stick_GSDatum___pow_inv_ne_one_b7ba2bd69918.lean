-- Prove2me | Theorems.hex_53.hex_d2.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:00.75714+00:00
-- url     : https://prove2.me/theorems/53d27f8f-7237-5190-b484-b11ef5c874e7
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum   pow inv ne one b7ba2bd69918: P2 M Discrete Groups sglob Stick GSDatum   pow inv ne one b7ba2bd69918
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum   pow inv ne one b7ba2bd69918 construction uses the P2 M Discrete Groups sglob Stick GSDatum   pow inv ne one b7ba2bd69918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L34-L36

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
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

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918 {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) : (D.ω ^ a)⁻¹ ≠ 1 := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«ω_pow_inv_ne_one» := P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
