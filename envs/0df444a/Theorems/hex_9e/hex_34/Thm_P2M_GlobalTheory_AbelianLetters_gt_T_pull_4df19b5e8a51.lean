-- Prove2me | Theorems.hex_9e.hex_34.Thm_P2M_GlobalTheory_AbelianLetters_gt_T_pull_4df19b5e8a51
-- name    : P2M_GlobalTheory_AbelianLetters_gt_T_pull_4df19b5e8a51
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:05:54.078174+00:00
-- url     : https://prove2.me/theorems/9e341f63-6777-5232-8eaa-c563e69d9801
-- title:
--   P2 M Global Theory Abelian Letters gt T pull 4df19b5e8a51: P2 M Global Theory Abelian Letters gt T pull 4df19b5e8a51
-- statement:
--   The P2 M Global Theory Abelian Letters gt T pull 4df19b5e8a51 construction uses the P2 M Global Theory Abelian Letters gt T pull 4df19b5e8a51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L49-L54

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

theorem P2M_GlobalTheory_AbelianLetters_gt_T_pull_4df19b5e8a51 {T T' : Over (Sp R)} {b : T ⟶ D.P.A} {b' : T' ⟶ D.P.A} {h : T'.left ⟶ T.left}
    (e : b'.left = h ≫ b.left) (χ : D.X) :
    Out.DegPre.gtφT D T' b' χ = fun k => h ≫ Out.DegPre.gtφT D T b χ k := by sorry

alias «GlobalTheory».«AbelianLetters».«gtφT_pull» := P2M_GlobalTheory_AbelianLetters_gt_T_pull_4df19b5e8a51
