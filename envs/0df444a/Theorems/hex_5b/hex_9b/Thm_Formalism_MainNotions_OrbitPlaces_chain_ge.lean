-- Prove2me | Theorems.hex_5b.hex_9b.Thm_Formalism_MainNotions_OrbitPlaces_chain_ge
-- name    : Formalism.MainNotions.OrbitPlaces.chain_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:06.624137+00:00
-- url     : https://prove2.me/theorems/5b9b6f25-fd59-5782-8393-008b895267ed
-- title:
--   Orbit Places: chain ge
-- statement:
--   The Orbit Places construction uses the chain ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L779-L791
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L779-L791

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (w : D.what₂.places.Pl)

theorem Formalism.MainNotions.OrbitPlaces.chain_ge (s : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, KG M w i (s (i + 1))) (x : (M.lat 0).V)
    (hx : x ∈ locW D.what₂.places w (M.lat 0).L) :
    ∃ y, M.emb n y = Formalism.ThetaLiftIndependence.chainOpM C.wt C.Kmap n (M.emb 0 x) ∧ VGe D w (M.lat n).L y (∑ j ∈ Finset.Icc 1 n, s j) := by sorry
