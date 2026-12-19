-- Prove2me | Theorems.hex_58.hex_24.Thm_UpperTheory_Gal_Wt_famOf_apply
-- name    : UpperTheory.Gal.Wt.famOf_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:48:20.643481+00:00
-- url     : https://prove2.me/theorems/5824c067-4a05-56b7-942c-d7dcd96ce289
-- title:
--   Wt: fam Of apply
-- statement:
--   The Wt construction uses the fam Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/FamOfApply.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/FamOfApply.lean#L80-L83

import Definitions.hex_4b.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_WtDefs
import Definitions.hex_e3.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_FamOfApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Wt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Wt.famOf_apply {W : Wt E a} (n : UA E a → GL (Fin a) ℂ) (ν : DomWeight a) {Q : Type} [Fintype Q] (f : Q → algForms W)
    (P : Q → MvPolynomial (Fin a × Fin a) ℂ) (X : Q → GL (Fin a) ℂ) (y₁ y₂ : GL (Fin a) ℂ) (v : W.Sp) (g : UA E a) :
    famOf n ν f P X y₁ y₂ v g = ∑ q, pev (P q) (n g * y₂) * delta ν (X q * (n g * y₁)) * (f q).1 v g := by sorry
