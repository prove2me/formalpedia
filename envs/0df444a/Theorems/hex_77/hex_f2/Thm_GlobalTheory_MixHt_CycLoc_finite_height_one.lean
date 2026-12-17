-- Prove2me | Theorems.hex_77.hex_f2.Thm_GlobalTheory_MixHt_CycLoc_finite_height_one
-- name    : GlobalTheory.MixHt.CycLoc.finite_height_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:59.159574+00:00
-- url     : https://prove2.me/theorems/77f2c6b3-c01a-50cd-879a-ae23bed7e4e0
-- title:
--   Cyc Loc: finite height one
-- statement:
--   The Cyc Loc construction uses the finite height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumMultResCycIndicatorSymm.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumMultResCycIndicatorSymm.lean#L27-L43

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_01.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthSumHeightOneDisjointDivisorsStatement
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbient
import Definitions.hex_3a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAddPointClosureDimEqDimStatement
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMultResCycIndicatorSymm
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixHt GlobalTheory.MixHt.CycLoc

theorem GlobalTheory.MixHt.CycLoc.finite_height_one (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (a : R) (ha : a ≠ 0) :
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ a ∈ p.asIdeal}.Finite := by sorry
