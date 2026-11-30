-- Prove2me | Theorems.hex_d9.hex_6d.Thm_DiscreteGroups_sglob_Stick_GSDatum_pow_le_val_g_small
-- name    : DiscreteGroups.sglob.Stick.GSDatum.pow_le_val_g_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:09.525276+00:00
-- url     : https://prove2.me/theorems/d96dbec3-e39b-542f-bedc-4ad738382663
-- title:
--   GSDatum: pow le val g small
-- statement:
--   The GSDatum construction uses the pow le val g small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L38-L52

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

theorem DiscreteGroups.sglob.Stick.GSDatum.pow_le_val_g_small {a : ℕ} (ha : a < p ^ f - 1) :
    Q.intValuation (D.ζ - 1) ^ a ≤ Q.intValuation (D.g a) := by sorry
