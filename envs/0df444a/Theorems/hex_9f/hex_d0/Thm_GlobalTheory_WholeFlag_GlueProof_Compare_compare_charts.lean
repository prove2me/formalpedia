-- Prove2me | Theorems.hex_9f.hex_d0.Thm_GlobalTheory_WholeFlag_GlueProof_Compare_compare_charts
-- name    : GlobalTheory.WholeFlag.GlueProof.Compare.compare_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:27.335542+00:00
-- url     : https://prove2.me/theorems/9fd07d73-69e8-5a20-8ba5-67e39b6f3507
-- title:
--   Compare: compare charts
-- statement:
--   The Compare construction uses the compare charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartDegreeFormula.lean#L123-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartDegreeFormula.lean#L123-L189

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompareFrames
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WValAtLeOneAndUnitAt
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartHeightBoundStatement
import Definitions.hex_35.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartDegreeFormula
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof GlobalTheory.WholeFlag.GlueProof.Compare
open GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.WholeFlag.GlueProof.Compare.compare_charts : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ) (V : Cover Y) (W : Y.X.Opens) {ι : Type} (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField) (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (L : Fin g → LB V.X) (m : ℕ) (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ), Hyp A p V W U H J d T L m r → ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W → ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ∀ q b : Idx ι L, ⊤ ≤ yt ⁻¹ᵁ chartOpen V U H L m r q → ⊤ ≤ yt ⁻¹ᵁ chartOpen V U H L m r b → ∀ (k : Fin g) (i : Fin (g + g)), ((k : ℕ) < i → e.w (valAt (z ≫ V.j) (((chartM V H J q)⁻¹ * chartM V H J b) i (Fin.castAdd g k))) < 1) ∧ e.w (valAt (z ≫ V.j) (((chartM V H J q)⁻¹ * chartM V H J b) (Fin.castAdd g k) (Fin.castAdd g k)) - valAt z ((chartC V H q k / chartC V H b k : V.G.functionFieldˣ) : V.G.functionField)) < 1 := by sorry
