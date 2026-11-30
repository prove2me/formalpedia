-- Prove2me | Theorems.hex_94.hex_0f.Thm_P2M_GlobalTheory_ArcQ_TorusLetter_gt_T_eq_270c4dbae87c
-- name    : P2M_GlobalTheory_ArcQ_TorusLetter_gt_T_eq_270c4dbae87c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:39.624823+00:00
-- url     : https://prove2.me/theorems/940fc13b-a7b5-5daf-94d5-ec023329d2a5
-- title:
--   P2 M Global Theory Arc Q Torus Letter gt T eq 270c4dbae87c: P2 M Global Theory Arc Q Torus Letter gt T eq 270c4dbae87c
-- statement:
--   The P2 M Global Theory Arc Q Torus Letter gt T eq 270c4dbae87c construction uses the P2 M Global Theory Arc Q Torus Letter gt T eq 270c4dbae87c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnVecTorusLetter.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnVecTorusLetter.lean#L45-L56

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TorusLetter
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem P2M_GlobalTheory_ArcQ_TorusLetter_gt_T_eq_270c4dbae87c {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {T : Over (Sp R)} (b : T ⟶ D.P.A) (x : D.X)
    (k : Fin 4) : Out.DegPre.gtφT D T b x k = b.left ≫ Out.DegPre.gtφT D D.P.A (𝟙 _) x k := by sorry

alias «GlobalTheory».«ArcQ».«TorusLetter».«gtφT_eq» := P2M_GlobalTheory_ArcQ_TorusLetter_gt_T_eq_270c4dbae87c
