-- Prove2me | Theorems.hex_c4.hex_2f.Thm_GlobalTheory_HTLine_Overlap_ratioAt_overlap_unit
-- name    : GlobalTheory.HTLine.Overlap.ratioAt_overlap_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:15:40.360557+00:00
-- url     : https://prove2.me/theorems/c42f2bc8-5fbf-5e52-a206-016185ddbac9
-- title:
--   Overlap: ratio At overlap unit
-- statement:
--   The Overlap construction uses the ratio At overlap unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatioAgreeOnOverlap.lean#L60-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatioAgreeOnOverlap.lean#L60-L113

import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSMulRegularNatCast
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_14.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPointsStatement
import Definitions.hex_5f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatioAgreeOnOverlap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Overlap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.HTLine.Overlap.ratioAt_overlap_unit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Z : Mdl Y i₀) st (V V' : Z.X.Opens) (A B : Γ(Z.X, V)) (A' B' : Γ(Z.X, V')), IsAffineOpen (V ⊓ V') → RatioAt Z st V ![A] ![B] → RatioAt Z st V' ![A'] ![B'] → ∃ u : Γ(Z.X, V ⊓ V')ˣ, u.val * ((Z.X.presheaf.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op).hom A' * (Z.X.presheaf.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op).hom B) = (Z.X.presheaf.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op).hom B' * (Z.X.presheaf.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op).hom A := by sorry
