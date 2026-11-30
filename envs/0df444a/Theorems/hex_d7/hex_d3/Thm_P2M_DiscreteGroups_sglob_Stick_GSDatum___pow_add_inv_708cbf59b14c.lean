-- Prove2me | Theorems.hex_d7.hex_d3.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:10.001725+00:00
-- url     : https://prove2.me/theorems/d7d34ac8-a369-5683-8b74-af520a9b86b0
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum   pow add inv 708cbf59b14c: P2 M Discrete Groups sglob Stick GSDatum   pow add inv 708cbf59b14c
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum   pow add inv 708cbf59b14c construction uses the P2 M Discrete Groups sglob Stick GSDatum   pow add inv 708cbf59b14c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L31-L32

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

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c (a b : ℕ) : (D.ω ^ (a + b))⁻¹ = (D.ω ^ a)⁻¹ * (D.ω ^ b)⁻¹ := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«ω_pow_add_inv» := P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c
