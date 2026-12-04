-- Prove2me | Theorems.hex_d1.hex_54.Thm_GlobalTheory_KerT_UK_inBox_congr
-- name    : GlobalTheory.KerT.UK.inBox_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:52.270404+00:00
-- url     : https://prove2.me/theorems/d1540adf-61aa-55f4-9c71-e5454cccfab3
-- title:
--   UK: in Box congr
-- statement:
--   The UK construction uses the in Box congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L419-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L419-L428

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
omit [StarRing E]

theorem GlobalTheory.KerT.UK.inBox_congr {K : Type} [Field K] {SB : Finset (HeightOneSpectrum (𝓞 E))} {cA cB : ℕ} {N M : Submodule (𝓞 E) (Sp E a)}
    {N' M' : Submodule (𝓞 E) (Sp E b)} {Ξ₀ : HomE E a b → K} (h₀ : InBox SB cA cB N N' Ξ₀)
    (h : ∀ Q ∈ SB, localization₂ Q.asIdeal N = localization₂ Q.asIdeal M) (h' : ∀ Q ∈ SB, localization₂ Q.asIdeal N' = localization₂ Q.asIdeal M') :
    InBox SB cA cB M M' Ξ₀ := by sorry
