-- Prove2me | Theorems.hex_87.hex_be.Thm_GlobalTheory_LocM_Cht_FamPf_exists_incl_of_isTrans
-- name    : GlobalTheory.LocM.Cht.FamPf.exists_incl_of_isTrans
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:26:34.832915+00:00
-- url     : https://prove2.me/theorems/87bee543-408b-52a7-8d4b-5a367e2ffa96
-- title:
--   Fam Pf: exists incl of is Trans
-- statement:
--   The Fam Pf construction uses the exists incl of is Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L53-L56

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.FamPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.Cht.FamPf.exists_incl_of_isTrans {i i₂ : Idx H p} {τ : (Y i₂).X ⟶ (Y i).X} {mu : SABMap (Y i₂).t (Y i).t τ} (h : IsTrans i i₂ τ mu) :
    ∃ b : i.c.V W →+* i₂.c.V W, IsIncl b ∧ τ ≫ (Y i).s = (Y i₂).s ≫ spMap b := by sorry
