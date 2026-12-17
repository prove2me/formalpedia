-- Prove2me | Theorems.hex_57.hex_1e.Thm_GlobalTheory_DetLineFlat_leviEq_zero_of_pshOff
-- name    : GlobalTheory.DetLineFlat.leviEq_zero_of_pshOff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:33:49.155501+00:00
-- url     : https://prove2.me/theorems/571e0047-26b9-5215-9027-14ca8c8087df
-- title:
--   Det Line Flat: levi Eq zero of psh Off
-- statement:
--   The Det Line Flat construction uses the levi Eq zero of psh Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLineChernFormFlat.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLineChernFormFlat.lean#L51-L73

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLineChernFormFlat
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.DetLineFlat

theorem GlobalTheory.DetLineFlat.leviEq_zero_of_pshOff {D : D7} {Y : DV.ShimX D.what₂.Tau} (T : Real0 Y) (B : ℝ) (c : Y.Comp) (u : Wt Y)
    (g : (T.M c).Fun) (hg : (T.M c).Smooth g) (σ : Fin ((T.M c).n + 1))
    (h₁ : ∀ x, x ∉ (T.M c).Z σ → g σ x = (T.F c).ph u σ x)
    (h₂ : ∀ x, x ∉ (T.M c).Z σ → (T.F c).ph (-u) σ x = -(T.F c).ph u σ x)
    (p₁ : PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th u σ + LocPot.ofFun ((T.F c).ph u σ)))
    (p₂ : PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th (-u) σ + LocPot.ofFun ((T.F c).ph (-u) σ))) :
    LeviEq ((T.M c).A σ) ((T.K B c).c1 (T.L B c u + (T.K B c).ar g) σ) (LocPot.ofFun fun _ => 0) := by sorry
