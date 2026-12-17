-- Prove2me | Theorems.hex_ae.hex_0b.Thm_GlobalTheory_RelGlue_frameOn_mono
-- name    : GlobalTheory.RelGlue.frameOn_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:23.997034+00:00
-- url     : https://prove2.me/theorems/ae0bb1b3-fb24-5245-ac0a-ff528082019e
-- title:
--   Rel Glue: frame On mono
-- statement:
--   The Rel Glue construction uses the frame On mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L25-L32

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_6e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBaseStatement
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantEmbeddingCoverStatement
import Definitions.hex_49.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtPStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegularStatement
import Definitions.hex_51.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartMinorDecompositionStatement
import Definitions.hex_a9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformStatement
import Definitions.hex_0d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformInverseStatement
import Definitions.hex_75.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelationFlagsDualAdeles
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelGlue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.RelGlue.frameOn_mono {C : CxSt F} {g : ℕ} {V : Cover Y} {W : Y.X.Opens} {U U' : V.X.Opens}
    {H : Matrix (Fin (g + g)) (Fin g) V.G.functionField} {d : Y.X → Fin g → Y.Fnˣ} {T : Y.X → Matrix (Fin g) (Fin g) Y.Fn}
    {A : Fin g → Adl C Y} {p : ℕ} {Um : Matrix (Fin (g + g)) (Fin g) V.X.functionField}
    {Lf : Matrix (Fin g) (Fin (g + g)) V.X.functionField} {c : Fin g → V.G.functionFieldˣ}
    (h : FrameOn V W U H d T A p Um Lf c) (hU : U' ≤ U) : FrameOn V W U' H d T A p Um Lf c := by sorry
