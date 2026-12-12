-- Prove2me | Theorems.hex_c0.hex_c0.Thm_Formalism_MainNotions_TraceSpectra_mlOf_ne_tp
-- name    : Formalism.MainNotions.TraceSpectra.mlOf_ne_tp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:51:49.689462+00:00
-- url     : https://prove2.me/theorems/c0c0b02c-9d89-5b07-b6f0-d2eb19d37d74
-- title:
--   Trace Spectra: ml Of ne tp
-- statement:
--   The Trace Spectra construction uses the ml Of ne tp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/MemSupportedOf.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/MemSupportedOf.lean#L73-L76

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {p : ℕ} {O : Type} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.TraceSpectra.mlOf_ne_tp (j : ZMod J) (y : ℤ) (j' : ZMod J) (m : Fin r) (h : 1 ≤ m.val) :
    mlOf Fr Dt.nL j y ≠ ML.tp j' m h := by sorry
