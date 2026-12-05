-- Prove2me | Theorems.hex_75.hex_71.Thm_GlobalTheory_KerT_UK_moveScal_dnN
-- name    : GlobalTheory.KerT.UK.moveScal_dnN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:26:38.916658+00:00
-- url     : https://prove2.me/theorems/7571e49d-b072-56a2-9334-b9e6353e0e81
-- title:
--   UK: move Scal dn N
-- statement:
--   The UK construction uses the move Scal dn N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L478-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UkTermOfMoveStep.lean#L478-L486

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
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.KerT.UK.moveScal_dnN (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (u : Pr.Word) (i : ℕ)
    {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} {d : Deco X.E (R.N i) (Pr.vT u) SG} {d' : Deco X.E (R.N (i + 1)) (Pr.vT u) SG'}
    (hd : d.Ok) (hd' : d'.Ok) {P : Pr.vT u} (hP : MoveHyp (Pr.vT u) SG P) (hP' : MoveHyp (Pr.vT u) SG' P) :
    moveScal Ch mu u i d.N (d.dnN P) d'.N (d'.dnN P) = (Pr.T u : X.K) ^ ((R.t + 1) / 2) := by sorry
