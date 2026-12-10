-- Prove2me | Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_Proposition5Numerics_fockR_monomial
-- name    : Formalism.MainNotions.Proposition5Numerics.fockR_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:41:27.928172+00:00
-- url     : https://prove2.me/theorems/cab4c983-7871-5e24-adfb-c17f7251ca2d
-- title:
--   Proposition5 Numerics: fock R monomial
-- statement:
--   The Proposition5 Numerics construction uses the fock R monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L27-L35

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Theorems.hex_ff.hex_87.Thm_Formalism_L2_G_Model_TS_fockR_monomial
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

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

theorem Formalism.MainNotions.Proposition5Numerics.fockR_monomial (G : MvPolynomial σ R) (mo : σ →₀ ℕ) (c : R) :
    fock G (monomial mo c) = G.coeff mo * c * (expFact mo : R) := by sorry
