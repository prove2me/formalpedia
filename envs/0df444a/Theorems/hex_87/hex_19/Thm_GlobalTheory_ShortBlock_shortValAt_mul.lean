-- Prove2me | Theorems.hex_87.hex_19.Thm_GlobalTheory_ShortBlock_shortValAt_mul
-- name    : GlobalTheory.ShortBlock.shortValAt_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:55:41.310757+00:00
-- url     : https://prove2.me/theorems/87195f92-d310-5321-9716-1d92a0904304
-- title:
--   Short Block: short Val At mul
-- statement:
--   The Short Block construction uses the short Val At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L683-L763
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L683-L763

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShortBlock.shortValAt_mul (hC : ChartIndepSt2) [StarRing (𝓞 E)] (nab : NabV Xo c) (hn : IsNab Xo c nab)
    {n₁ n₂ : ℕ} {Λ₁ : GenLat E n₁} {Λ₂ : GenLat E n₂} {N : ℕ} {a₁ a₂ : (E →+* ℂ) × ℕ → ℕ}
    {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (p₁ : P₁ ∈ harmL c Λ₁ a₁) (p₂ : P₂ ∈ harmL c Λ₂ a₂)
    (w₁ : (Fin n₁ → LevQ Dw l) → c.F) (w₂ : (Fin n₂ → LevQ Dw l) → c.F)
    {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {v₁ v₂ : S}
    (h₁ : ShortValAt Xo c nab w₁ Λ₁ 1 N P₁ y v₁) (h₂ : ShortValAt Xo c nab w₂ Λ₂ 1 N P₂ y v₂) :
    ShortValAt Xo c nab (BlockLatticeAdmissibility.blockDat w₁ w₂) (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) 1 N (BlockLatticeAdmissibility.blockPoly P₁ P₂) y (v₁ * v₂) := by sorry
