-- Prove2me | Theorems.hex_a5.hex_46.Thm_GlobalTheory_Survey_InertPlacesGoodSet_setCS_of_wordsAT
-- name    : GlobalTheory.Survey.InertPlacesGoodSet.setCS_of_wordsAT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:18:06.636664+00:00
-- url     : https://prove2.me/theorems/a5467ecb-7eb9-5b30-ad73-2f0605620135
-- title:
--   Inert Places Good Set: set CS of words AT
-- statement:
--   The Inert Places Good Set construction uses the set CS of words AT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L67-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/InertPlacesGoodSet.lean#L67-L94

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Theorems.hex_02.hex_aa.Thm_Formalism_MainNotions_N_nLet_neZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.InertPlacesGoodSet
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Module
variable {D : D7} {L : SizeData₂ D} {HW : HWOf D.loc} {i : D.nd.Loc}
    {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
    {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i}
    {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
    {Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw} {hG : Good (D.nbr i w hw).Kw 1 Cx.LL}
attribute [local instance] nLet_neZero

theorem GlobalTheory.Survey.InertPlacesGoodSet.setCS_of_wordsAT (h11 : 11 ≤ D.nd.l i) {Wd : WordDat (nLet i w hw)} {d : ℕ}
    (hb : WordBase L HW i r ρ π w hw Cx hG Wd) (hC : WordBaseC (HW := HW) ρ π hG Wd)
    (hA : WordsAT (D.nd.l i) Wd d)
    (T₁ T₂ : LatW i w hw Cx) (F : LatHom T₁.L T₂.L) (h2 : IsTwistedDualOfGaloisRep i ρ π w hw Cx T₂) (h1 : IsSubOfTwistedDualSums i r w hw Cx T₁)
    (hF : F.Onto) :
    RamifiedCoefficientChains.SetCS (WW HW i w hw Cx hG) d T₁ T₂ F Wd.sz Wd.S Wd.η Wd.m := by sorry
