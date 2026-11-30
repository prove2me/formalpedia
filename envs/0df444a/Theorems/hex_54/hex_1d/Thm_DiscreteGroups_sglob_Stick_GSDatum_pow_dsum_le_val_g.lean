-- Prove2me | Theorems.hex_54.hex_1d.Thm_DiscreteGroups_sglob_Stick_GSDatum_pow_dsum_le_val_g
-- name    : DiscreteGroups.sglob.Stick.GSDatum.pow_dsum_le_val_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:25.430133+00:00
-- url     : https://prove2.me/theorems/541d3a6b-b236-492e-8695-8a4a5646468c
-- title:
--   GSDatum: pow dsum le val g
-- statement:
--   The GSDatum construction uses the pow dsum le val g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L54-L74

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

theorem DiscreteGroups.sglob.Stick.GSDatum.pow_dsum_le_val_g {a : ℕ} (ha : a < p ^ f - 1) :
    Q.intValuation (D.ζ - 1) ^ dsum p a ≤ Q.intValuation (D.g a) := by sorry
