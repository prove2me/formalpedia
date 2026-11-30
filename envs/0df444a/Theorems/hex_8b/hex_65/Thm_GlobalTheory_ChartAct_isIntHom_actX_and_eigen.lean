-- Prove2me | Theorems.hex_8b.hex_65.Thm_GlobalTheory_ChartAct_isIntHom_actX_and_eigen
-- name    : GlobalTheory.ChartAct.isIntHom_actX_and_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:25.642453+00:00
-- url     : https://prove2.me/theorems/8b65e9b4-32bb-5adb-88b7-3c0cdfb5ce21
-- title:
--   Chart Act: is Int Hom act X and eigen
-- statement:
--   The Chart Act construction uses the is Int Hom act X and eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersActIntegralChartEigenDirections.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersActIntegralChartEigenDirections.lean#L30-L61

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigDirInt
import Definitions.hex_c0.hex_2d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDir
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersActIntegralChartEigenDirections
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
open GlobalTheory GlobalTheory.ChartAct
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth
  GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart GlobalTheory.LawLog

theorem GlobalTheory.ChartAct.isIntHom_actX_and_eigen (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (p : ℕ) [Fact p.Prime] (T : CDVR)
    (io : c.F →+* T.Fr) (X : ValExt T p) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y) (a : 𝓞 E) :
    IsIntHom (fgl Ch X) (fgl Ch X) (actX Ch X a) (tanX Ch X a) ∧
      ∀ ℓ : Lt1 Dw, (tanX Ch X a).mulVec (lieVec Ch X ℓ) = embX io X ℓ.1 a • lieVec Ch X ℓ := by sorry
