-- Prove2me | Theorems.hex_b3.hex_91.Thm_P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aeval_split__de8636671481
-- name    : P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aeval_split__de8636671481
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:43:07.404481+00:00
-- url     : https://prove2.me/theorems/b39128a6-958b-5389-a491-7f823aec41fd
-- title:
--   P2 M Formalism Representation Bounds Cohomology Torsion Bound Cyclotomic aeval split  de8636671481: P2 M Formalism Representation Bounds Cohomology Torsion Bound Cyclotomic aeval split  de8636671481
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology Torsion Bound Cyclotomic aeval split  de8636671481 construction uses the P2 M Formalism Representation Bounds Cohomology Torsion Bound Cyclotomic aeval split  de8636671481 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L86-L90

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

theorem P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aeval_split__de8636671481 {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] (g : V →ₗ[ℤ_[ℓ]] V)
    (R R' : Polynomial ℤ_[ℓ]) (h : R = C (R.eval 1) + (X - 1) * R') (x : V) :
    aeval g R x = (R.eval 1) • x + aeval g R' (g x - x) := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«TorsionBoundCyclotomic».«aeval_split'» := P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aeval_split__de8636671481
