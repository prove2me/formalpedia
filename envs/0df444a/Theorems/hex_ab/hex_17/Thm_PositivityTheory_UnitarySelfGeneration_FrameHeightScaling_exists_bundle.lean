-- Prove2me | Theorems.hex_ab.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_exists_bundle
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.exists_bundle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:10:15.012279+00:00
-- url     : https://prove2.me/theorems/ab1761fa-924c-5d68-bc3e-ca7d74d44c62
-- title:
--   Frame Height Scaling: exists bundle
-- statement:
--   The Frame Height Scaling construction uses the exists bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L198-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfB.lean#L198-L252

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Definitions.hex_cc.hex_f9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.exists_bundle (Z : RatModel o Ω) {m : ℕ} (t : Fin m → Ω) (ht : Z.HasDiv t) :
    ∃ (H : LB Z.Z) (_ : H.IsLB) (e : H.ι → Ω) (s : Fin m → H.Sec), Z.GenTriv H e ∧ (∀ k, Z.HasVal e (s k) (t k)) ∧
      ⨆ k, nonzeroLocus (s k) = ⊤ := by sorry
