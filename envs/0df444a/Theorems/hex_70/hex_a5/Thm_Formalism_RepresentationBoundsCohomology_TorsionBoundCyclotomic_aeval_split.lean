-- Prove2me | Theorems.hex_70.hex_a5.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aeval_split
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.aeval_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:35:11.307643+00:00
-- url     : https://prove2.me/theorems/70a5b1ce-fd80-4343-b7b4-c1a1d6a405a3
-- title:
--   Torsion Bound Cyclotomic: aeval split
-- statement:
--   The Torsion Bound Cyclotomic construction uses the aeval split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L80-L84

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.aeval_split {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] (g : V →ₗ[ℤ_[ℓ]] V)
    (R R' : Polynomial ℤ_[ℓ]) (h : R = C (R.eval 1) + (X - 1) * R') (x : V) :
    aeval g R x = (R.eval 1) • x + (g (aeval g R' x) - aeval g R' x) := by sorry
