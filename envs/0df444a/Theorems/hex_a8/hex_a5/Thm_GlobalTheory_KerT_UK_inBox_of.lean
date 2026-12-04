-- Prove2me | Theorems.hex_a8.hex_a5.Thm_GlobalTheory_KerT_UK_inBox_of
-- name    : GlobalTheory.KerT.UK.inBox_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:46.656407+00:00
-- url     : https://prove2.me/theorems/a8a5bb3a-2c93-5feb-92bd-749aa4dc31ac
-- title:
--   UK: in Box of
-- statement:
--   The UK construction uses the in Box of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L399-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L399-L416

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.KerT.UK.inBox_of {K : Type} [Field K] {SA SB : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ Q, Q ∈ SA ↔ Q ∈ ST ∨ Q ∈ SB) {cA cB : ℕ}
    {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd' : d'.Ok) {M : Submodule (𝓞 E) (Sp E a)} {M' : Submodule (𝓞 E) (Sp E b)}
    {Ξ₀ : HomE E a b → K} (h₀ : InBox SB cA cB M M' Ξ₀)
    (h1 : ∀ x, Rel d d' x → ∀ Q : ST, ∀ v ∈ localization₂ Q.1.asIdeal M, x v ∈ localization₂ Q.1.asIdeal M')
    (h2 : ∀ z : HomE E a b, ∀ Q : ST, (∀ v ∈ localization₂ Q.1.asIdeal M, z v ∈ localization₂ Q.1.asIdeal M') →
      ∀ v ∈ d.at Q.1, (cB : 𝓞 E) • z v ∈ d'.at Q.1 ∧ d'.f Q ((cB : 𝓞 E) • z v) = 0) :
    InBox SA cA cB M M' fun x => phiT K d d' x * Ξ₀ x := by sorry
