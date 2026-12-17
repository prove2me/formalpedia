-- Prove2me | Theorems.hex_5c.hex_70.Thm_GlobalTheory_ShFam_ParamTwo_arMix_apply
-- name    : GlobalTheory.ShFam.ParamTwo.arMix_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:03:29.685622+00:00
-- url     : https://prove2.me/theorems/5c70b38e-846c-5d4e-a189-8eefeb389189
-- title:
--   Param Two: ar Mix apply
-- statement:
--   The Param Two construction uses the ar Mix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L211-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L211-L218

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ)
variable (fl : s.Flag) {C : CxSt D.what₂.LL} (hm : ∀ k, Mets (fl.C k) C)

theorem GlobalTheory.ShFam.ParamTwo.arMix_apply (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (Q : MvPolynomial (Vm D.what₂.Tau N) ℝ) :
    (arIn s fl hm).arMix Sx R p Q = ∑ k, numL (polar fun w => (adlOf (fl.C k) (hm k) w).arTop)
      (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1) (mixE (S := S) Sx R p Q) := by sorry
