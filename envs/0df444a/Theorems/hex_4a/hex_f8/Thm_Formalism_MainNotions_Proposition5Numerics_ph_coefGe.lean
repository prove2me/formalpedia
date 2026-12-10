-- Prove2me | Theorems.hex_4a.hex_f8.Thm_Formalism_MainNotions_Proposition5Numerics_ph_coefGe
-- name    : Formalism.MainNotions.Proposition5Numerics.ph_coefGe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:09:47.078168+00:00
-- url     : https://prove2.me/theorems/4af8d5e2-d7e1-5f66-90f6-92bdfb2f5f70
-- title:
--   Proposition5 Numerics: ph coef Ge
-- statement:
--   The Proposition5 Numerics construction uses the ph coef Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L38-L47

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.ph_coefGe (Dt : SignedChainData p O r J) {R : MvPolynomial (ML J Dt.nL r × Fin r) (KK O)} {t : ℝ}
    (hR : CoefGe p R t) : CoefGe p (Dt.ph R) t := by sorry
