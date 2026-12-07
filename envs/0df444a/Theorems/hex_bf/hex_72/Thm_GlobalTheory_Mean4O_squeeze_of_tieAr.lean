-- Prove2me | Theorems.hex_bf.hex_72.Thm_GlobalTheory_Mean4O_squeeze_of_tieAr
-- name    : GlobalTheory.Mean4O.squeeze_of_tieAr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:38.03042+00:00
-- url     : https://prove2.me/theorems/bf7251d3-b567-5561-b49f-7102c8e81e59
-- title:
--   Mean4 O: squeeze of tie Ar
-- statement:
--   The Mean4 O construction uses the squeeze of tie Ar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqueezeOfTieAr.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqueezeOfTieAr.lean#L16-L36

import Mathlib
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_51.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeightStatement
import Definitions.hex_c1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmallStatement
import Definitions.hex_39.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqueezeOfTieAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.squeeze_of_tieAr : GlobalTheory.Published.VolNef → GlobalTheory.Published.VolGe → GlobalTheory.Published.ArCalc →
    ∀ (D : D7) (Y : ShimX D.what₂.Tau) (A : SlopeTestRemainingChoices Y), TieAr A → Squeeze A := by sorry
