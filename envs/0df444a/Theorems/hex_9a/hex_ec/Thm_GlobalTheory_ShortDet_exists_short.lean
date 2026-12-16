-- Prove2me | Theorems.hex_9a.hex_ec.Thm_GlobalTheory_ShortDet_exists_short
-- name    : GlobalTheory.ShortDet.exists_short
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:12:09.988211+00:00
-- url     : https://prove2.me/theorems/9aec1a97-b1f2-5eff-a566-5779b162ddbd
-- title:
--   Short Det: exists short
-- statement:
--   The Short Det construction uses the exists short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeOfDetEqZero.lean#L279-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeOfDetEqZero.lean#L279-L337

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.LevDesc GlobalTheory.CompHS
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut LevelMod)
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {V : (c.F →+* ℂ) → HSp D}
  {dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r}

theorem GlobalTheory.ShortDet.exists_short (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A.Coprime l.M) (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ))
    (S : Subgroup (LevelAut Dw l)) (la : AllWt.Weight Dw) {β Λ N : ℝ} (hβ : 1 ≤ β) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hsup : ∀ Z, SupBdWt U x V dict Z la β)
    (hspan : ∀ Z, Submodule.span c.F (latOn U Z (wtOf Dw la 0) : Set (cuspOn U Z (wtOf Dw la 0))) = ⊤)
    (hgen : ∀ Z, ∃ (n : ℕ) (w : Fin n → cuspOn U Z (wtOf Dw la 0)) (abelian₂ : ℝ),
      IsShortGen (normOn U x V dict Z (wtOf Dw la 0)) (latOn U Z (wtOf Dw la 0)) w abelian₂ ∧ abelian₂ ≤ Λ ∧ (n : ℝ) ≤ N)
    {u₀ : Rul Xo c} (h₀ : u₀ ∈ cuspW Xo c U (wtOf Dw la 0))
    (hd₀ : ∀ f ∈ secRing Xo c, levDet Xo c S u₀ * f = 0 → f = 0) :
    ∃ u : cuspW Xo c U (wtOf Dw la 0), u ∈ latW U _ ∧ (∀ f ∈ secRing Xo c, levDet Xo c S u * f = 0 → f = 0) ∧
      ∀ σ z, homN (U (goodOf c σ)) x (wtOf Dw la 0) u z ≤ N * (Nat.card S ^ 2 * (β * Λ)) := by sorry
