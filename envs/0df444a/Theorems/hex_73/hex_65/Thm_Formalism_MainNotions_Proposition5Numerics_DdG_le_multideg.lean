-- Prove2me | Theorems.hex_73.hex_65.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_le_multideg
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.le_multideg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:45:34.484946+00:00
-- url     : https://prove2.me/theorems/7365d62c-d748-5655-b58a-1ff64d3d8997
-- title:
--   Dd G: le multideg
-- statement:
--   The Dd G construction uses the le multideg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L204-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L204-L219

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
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

theorem Formalism.MainNotions.Proposition5Numerics.DdG.le_multideg (Dt : SignedChainData p O r J) (mo : ML J Dt.nL r × Fin r →₀ ℕ) (y0 : ML J Dt.nL r)
    (t : TL J Dt.nL r) (k : ℕ) (he : ∀ c, eV Dt (y0, c) = Finsupp.single (t, c) k) :
    k * ∑ c, mo (y0, c) ≤ multideg (∑ v ∈ mo.support, mo v • eV Dt v) t := by sorry
