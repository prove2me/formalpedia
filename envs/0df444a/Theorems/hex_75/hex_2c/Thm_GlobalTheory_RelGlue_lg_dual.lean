-- Prove2me | Theorems.hex_75.hex_2c.Thm_GlobalTheory_RelGlue_lg_dual
-- name    : GlobalTheory.RelGlue.lg_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:38.647281+00:00
-- url     : https://prove2.me/theorems/752ccb6b-9f77-5fb8-9404-7406ad537c90
-- title:
--   Rel Glue: lg dual
-- statement:
--   The Rel Glue construction uses the lg dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L56-L78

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
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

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

theorem GlobalTheory.RelGlue.lg_dual {C : CxSt F} {g : ℕ} {A B : Fin g → Adl C Y} {p : ℕ} (hAB : DualAt A B p) (V : Cover Y)
    {v : HeightOneSpectrum (𝓞 F)} (hv : resP v = p) (e : Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G)
    (hz : z ≫ V.π = y.1) (l : Fin g) (c : V.G.functionFieldˣ)
    (hu : UnitAt (below z) (V.φ (genAt (A l.rev).D (below y.1)) * c))
    (hlg : (A l.rev).lg v e y = Real.log (e.w (valAt z (V.φ (genAt (A l.rev).D (below y.1)) * (c : V.G.functionField))))) :
    (B l).lg v e y =
      Real.log (e.w (valAt z (V.φ (genAt (B l).D (below y.1)) * ((c⁻¹ : V.G.functionFieldˣ) : V.G.functionField)))) := by sorry
