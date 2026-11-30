-- Prove2me | Theorems.hex_96.hex_c4.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_unit_of_not_dvd
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.unit_of_not_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:43:23.982544+00:00
-- url     : https://prove2.me/theorems/96c4fe05-d73f-57ac-a14f-2c4e37496ae5
-- title:
--   Torsion Bound Cyclotomic: unit of not dvd
-- statement:
--   The Torsion Bound Cyclotomic construction uses the unit of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L45-L52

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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.unit_of_not_dvd {d : ℕ} (h : ¬ ℓ ∣ d) : IsUnit (d : ℤ_[ℓ]) := by sorry
