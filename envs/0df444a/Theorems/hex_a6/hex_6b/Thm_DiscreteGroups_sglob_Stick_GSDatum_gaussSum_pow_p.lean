-- Prove2me | Theorems.hex_a6.hex_6b.Thm_DiscreteGroups_sglob_Stick_GSDatum_gaussSum_pow_p
-- name    : DiscreteGroups.sglob.Stick.GSDatum.gaussSum_pow_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:07.271444+00:00
-- url     : https://prove2.me/theorems/a66b2777-f150-56ab-85ff-b6381496cee5
-- title:
--   GSDatum: gauss Sum pow p
-- statement:
--   The GSDatum construction uses the gauss Sum pow p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L22-L29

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

theorem DiscreteGroups.sglob.Stick.GSDatum.gaussSum_pow_p (χ : MulChar k A) : gaussSum (χ ^ p) D.ψ = gaussSum χ D.ψ := by sorry
