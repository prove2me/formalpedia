-- Prove2me | Theorems.hex_9f.hex_eb.Thm_GlobalTheory_FullFlagDim_trdeg_ge_of_generic
-- name    : GlobalTheory.FullFlagDim.trdeg_ge_of_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:51.840207+00:00
-- url     : https://prove2.me/theorems/9feb3199-607b-57e9-8d4a-61c44ed11346
-- title:
--   Full Flag Dim: trdeg ge of generic
-- statement:
--   The Full Flag Dim construction uses the trdeg ge of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegGeneric.lean#L32-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegGeneric.lean#L32-L77

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
import Definitions.hex_f5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowEquivSigma
import Definitions.hex_68.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationIndependentMaximalStatement
import Definitions.hex_64.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTrdegValuationBoundStatement
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameConjugateFieldsAgreeStatement
import Definitions.hex_b7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicallyIndependentLeTrdegStatement
import Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegGeneric
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.FlagGen
open GlobalTheory GlobalTheory.FullFlagDim

theorem GlobalTheory.FullFlagDim.trdeg_ge_of_generic : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
    (Z : Mdl Y i₀), (∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) → ∀ (a : Fin Z.m) (x : Sp Γ(Z.X, (Z.U a).1)),
    (∀ x' : Sp Γ(Z.X, (Z.U a).1), (Z.chart a ≫ Z.π) x' = (Z.chart a ≫ Z.π) x → x' ⤳ x → x' = x) →
    ((∑ τ : E →+* ℂ, (Dw.mult τ).choose 2 : ℕ) : Cardinal) ≤
    @Algebra.trdeg ((Y Z.i).X.residueField ((Z.chart a ≫ Z.π) x)) ((Sp Γ(Z.X, (Z.U a).1)).residueField x) _ _
      ((Z.chart a ≫ Z.π).residueFieldMap x).hom.toAlgebra := by sorry
