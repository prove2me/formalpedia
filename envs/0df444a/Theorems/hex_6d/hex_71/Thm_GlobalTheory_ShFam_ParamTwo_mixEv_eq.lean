-- Prove2me | Theorems.hex_6d.hex_71.Thm_GlobalTheory_ShFam_ParamTwo_mixEv_eq
-- name    : GlobalTheory.ShFam.ParamTwo.mixEv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:39:36.692471+00:00
-- url     : https://prove2.me/theorems/6d719b81-a7fb-5ef2-9d35-af14a40f82e9
-- title:
--   Param Two: mix Ev eq
-- statement:
--   The Param Two construction uses the mix Ev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L201-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean#L201-L209

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem GlobalTheory.ShFam.ParamTwo.mixEv_eq (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (k : s.Comp) :
    ((arIn s fl hm).mixEv Sx R p k : MvPolynomial (Vm D.what₂.Tau N) ℝ →ₐ[ℝ] MvPolynomial (Sym D.host.E →₀ ℤ) ℝ) =
      mixE (S := S) Sx R p := by sorry
