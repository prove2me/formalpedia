-- Prove2me | Theorems.hex_cb.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_gr_le_of_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatChart.gr_le_of_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:29.972792+00:00
-- url     : https://prove2.me/theorems/cbafd09f-8b01-5117-b3f6-f9a0cf1685bf
-- title:
--   Lat Chart: gr le of frame
-- statement:
--   The Lat Chart construction uses the gr le of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L276-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L276-L305

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.LatChart.gr_le_of_frame (w β : Module.Basis (Fin r) Ω E) {L : Lat ξ E} {q : Cpt ξ}
    (hfr : L.IsFrameAt β q) (hst : ∀ j, flagStep Ω β j = flagStep Ω w j) (i : Fin r) {t : Ω}
    (ht : t ∈ L.gr w i q) : ∃ c ∈ regAt ξ q, t = c * w.repr (β i) i := by sorry
