-- Prove2me | Theorems.hex_b7.hex_17.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of___eq_884b2003ae73
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of___eq_884b2003ae73
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:09.300448+00:00
-- url     : https://prove2.me/theorems/b7175549-5cb7-5ec6-82d6-9f38208fde16
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Psh of   eq 884b2003ae73: P2 M Ground Theory Heights  Heights Analytic Limit is Psh of   eq 884b2003ae73
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Psh of   eq 884b2003ae73 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Psh of   eq 884b2003ae73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEScale.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEScale.lean#L13-L17

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_5c.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEScale
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd isPshRsmul maMeasureMono maMeasure_thm mIntegrableCont
  mIntSymm mIntRsmul st_mInt_congr_phi)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of___eq_884b2003ae73 {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    {P Q : LocPot X} (hP : IsPsh A P) (hU : ∀ x, Q.U x ⊆ P.U x) (hφ : Q.φ = P.φ) : IsPsh A Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isPsh_of_φ_eq» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of___eq_884b2003ae73
