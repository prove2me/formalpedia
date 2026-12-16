-- Prove2me | Theorems.hex_d5.hex_f9.Thm_GlobalTheory_TraceLattice_bar_bar
-- name    : GlobalTheory.TraceLattice.bar_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:56:35.376599+00:00
-- url     : https://prove2.me/theorems/d5f96f7a-bff3-5679-9474-43c4a5a8af2f
-- title:
--   Trace Lattice: bar bar
-- statement:
--   The Trace Lattice construction uses the bar bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmFieldTraceFormGramMatrixPosDef.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmFieldTraceFormGramMatrixPosDef.lean#L32-L34

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_94.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmFieldTraceFormGramMatrixPosDef
import Theorems.hex_ac.hex_f7.Thm_GlobalTheory_CompRat_ConjIsometry_bar_bar
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_HeckeTate_bar_bar
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_SimMb_bar_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)

theorem GlobalTheory.TraceLattice.bar_bar (a : 𝓞 E) : H.bar (H.bar a) = a := by sorry
