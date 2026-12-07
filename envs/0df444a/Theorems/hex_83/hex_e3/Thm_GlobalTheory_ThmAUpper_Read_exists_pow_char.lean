-- Prove2me | Theorems.hex_83.hex_e3.Thm_GlobalTheory_ThmAUpper_Read_exists_pow_char
-- name    : GlobalTheory.ThmAUpper.Read.exists_pow_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:00.647982+00:00
-- url     : https://prove2.me/theorems/83e3c8c2-5beb-593e-8629-77162f6984d5
-- title:
--   Read: exists pow char
-- statement:
--   The Read construction uses the exists pow char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L199-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L199-L244

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightExceedsCenterBound
import Definitions.hex_04.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastMemBelow
import Definitions.hex_55.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFieldDataAbelian
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.ThmAUpper GlobalTheory.ThmAUpper.Read
open GlobalTheory.ToricDenom

theorem GlobalTheory.ThmAUpper.Read.exists_pow_char {D : D7} {C : Formalism.L2.Host.CharFrame D} {nch : NChoice D} {Tp : Formalism.L2.Host.TupTied D C nch}
    (hψ : Formalism.L2.Host.PsiChoiceCompatible D C nch Tp) {w : D.what₂.places.Pl} (hw : TwistedAt D w)
    (hval : (Tp.psi w).ValuesIn 0 D.what₂.embLL) (ι : ℂ →+* Kbar D.ntw (nch.twI w))
    (J : FractionRing (D.ntw.Ok (nch.twI w) (nch.k' w)) →+* Kbar D.ntw (nch.twI w)) :
    ∃ e : ℤ, IsCoprime e (D.ntw.l (nch.twI w) : ℤ) ∧ ∀ {c : Ideal (OF D.host.E)}, c ≠ ⊥ →
      ∀ π : PicO c →* D.ntw.RCG (nch.twI w) (nch.Q w), IsRecMap D.ntw (nch.twI w) (nch.Q w) π → ∀ y : (Af D.host.E)ˣ,
        ι ((finPart (Tp.psi w) y ^ e : ℂˣ) : ℂ) = J (algebraMap (D.ntw.Ok (nch.twI w) (nch.k' w)) _
          (nch.psi' w (π (QuotientGroup.mk y)) : D.ntw.Ok (nch.twI w) (nch.k' w))) := by sorry
