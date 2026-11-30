-- Prove2me | Theorems.hex_83.hex_ed.Thm_Formalism_L2_NC_cycFrob_holds
-- name    : Formalism.L2.NC.cycFrob_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:59.288594+00:00
-- url     : https://prove2.me/theorems/83ed599e-4b7d-5be1-8dd5-f4a3b54a818f
-- title:
--   NC: cyc Frob holds
-- statement:
--   The NC construction uses the cyc Frob holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L166-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L166-L233

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem Formalism.L2.NC.cycFrob_holds [IsAlgClosed Ω] [CharZero Ω] (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
    (hpl : ∀ P, IsPlaceOver (pl P) P) (l : ℕ) [Fact l.Prime] : CycFrob pl l := by sorry
