-- Prove2me | Theorems.hex_d3.hex_5d.Thm_Formalism_MainNotions_Proposition5Numerics_fockR_sum
-- name    : Formalism.MainNotions.Proposition5Numerics.fockR_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:46:38.026749+00:00
-- url     : https://prove2.me/theorems/d35dedd5-b2c6-5a27-b8d4-7b2bd7f0d5bb
-- title:
--   Proposition5 Numerics: fock R sum
-- statement:
--   The Proposition5 Numerics construction uses the fock R sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L21-L25

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {R : Type} [CommRing R] {σ : Type}

theorem Formalism.MainNotions.Proposition5Numerics.fockR_sum {ι : Type} (G : MvPolynomial σ R) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    fock G (∑ i ∈ s, f i) = ∑ i ∈ s, fock G (f i) := by sorry
