-- Prove2me | Theorems.hex_68.hex_c2.Thm_GlobalTheory_AbelianLetters_valR_of_isPull
-- name    : GlobalTheory.AbelianLetters.valR_of_isPull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:20:11.51651+00:00
-- url     : https://prove2.me/theorems/68c20e68-9053-5660-90a4-6fd1da250da2
-- title:
--   Abelian Letters: val R of is Pull
-- statement:
--   The Abelian Letters construction uses the val R of is Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L61-L67

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R}

theorem GlobalTheory.AbelianLetters.valR_of_isPull {A : Type} [CommRing A] {p : Sp A ⟶ Sp R} {T : Over (Sp R)} {g : Out.GtPt D T}
    {g' : Out.GtPt D (Over.mk p)} {h : Sp A ⟶ T.left} (H : Out.GtPt.IsPull (T' := Over.mk p) h g g') (χ : D.X)
    (j : Fin 4 → D.P.L.ι) :
    valR (𝟙 (Sp A)) (LB.wchart D.P.L (Out.DegPre.gtφT D (Over.mk p) g'.b χ) j) ((g'.s χ).s j).val =
      valR h (LB.wchart D.P.L (Out.DegPre.gtφT D T g.b χ) j) ((g.s χ).s j).val := by sorry
