-- Prove2me | Theorems.hex_d6.hex_bb.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_ph_monomial_one
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.ph_monomial_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:46:53.057691+00:00
-- url     : https://prove2.me/theorems/d6bb7dbd-4900-5616-a444-8c66f6fe9301
-- title:
--   Dd G: ph monomial one
-- statement:
--   The Dd G construction uses the ph monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L192-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L192-L202

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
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
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.DdG.ph_monomial_one (Dt : SignedChainData p O r J) (mo : ML J Dt.nL r × Fin r →₀ ℕ) :
    Dt.ph (monomial mo (1 : KK O)) = monomial (∑ v ∈ mo.support, mo v • eV Dt v) 1 := by sorry
