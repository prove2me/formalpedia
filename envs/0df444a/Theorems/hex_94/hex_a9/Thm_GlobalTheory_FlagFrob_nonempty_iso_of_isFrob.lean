-- Prove2me | Theorems.hex_94.hex_a9.Thm_GlobalTheory_FlagFrob_nonempty_iso_of_isFrob
-- name    : GlobalTheory.FlagFrob.nonempty_iso_of_isFrob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:02:02.419976+00:00
-- url     : https://prove2.me/theorems/94a973dd-36b9-52b7-9f87-6994461a3564
-- title:
--   Flag Frob: nonempty iso of is Frob
-- statement:
--   The Flag Frob construction uses the nonempty iso of is Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFrobeniusScaling.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFrobeniusScaling.lean#L24-L29

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExistsStatement
import Definitions.hex_04.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditiveStatement
import Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusChernClassScalingStatement
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagFrob
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime]
  [CharZero O] [CharP (ResidueField O) p] {B : GlobalTheory.Vert.Model O}

theorem GlobalTheory.FlagFrob.nonempty_iso_of_isFrob {F F' G G' : B.X.Modules} (h : IsFrob p F G) (h' : IsFrob p F' G')
    (e : Nonempty (F ≅ F')) : Nonempty (G ≅ G') := by sorry
