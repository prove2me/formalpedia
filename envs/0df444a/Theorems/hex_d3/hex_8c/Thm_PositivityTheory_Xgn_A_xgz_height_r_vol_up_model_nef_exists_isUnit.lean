-- Prove2me | Theorems.hex_d3.hex_8c.Thm_PositivityTheory_Xgn_A_xgz_height_r_vol_up_model_nef_exists_isUnit
-- name    : PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_nef.exists_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:53.687354+00:00
-- url     : https://prove2.me/theorems/d38ceb70-ebd7-5edb-a4f5-8702f698ab60
-- title:
--   A xgz height r vol up model nef: exists is Unit
-- statement:
--   The A xgz height r vol up model nef construction uses the exists is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzHeightRVolUpModelNef.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzHeightRVolUpModelNef.lean#L109-L129

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzHeightRVolUpModelNef
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_10.hex_29.Thm_GlobalTheory_Specialise_HasCoords_exists_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_nef
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
variable {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
  {M : RatModel (𝓞 K) Ω}
omit [NumberField K]

theorem PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_nef.exists_isUnit (ev : V →ₗ[K] Ω) (c : Ω) {z : M.Z} {ι : Type} (w : ι → V)
    (hc : ∀ i, ev (w i) / c ∈ M.O z) {v : V} (hv : v ∈ Submodule.span ℤ (Set.range w)) (h : ev v / c ∈ M.O z)
    (hu : IsUnit (⟨_, h⟩ : M.O z)) : ∃ i, IsUnit (⟨_, hc i⟩ : M.O z) := by sorry
