-- Prove2me | Theorems.hex_cb.hex_5b.Thm_GlobalTheory_LvT_Built_Box_intAt_of_xiAt
-- name    : GlobalTheory.LvT.Built.Box.intAt_of_xiAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:08.729758+00:00
-- url     : https://prove2.me/theorems/cb5babf3-9208-5001-837e-b8ee7d00a4e5
-- title:
--   Box: int At of xi At
-- statement:
--   The Box construction uses the int At of xi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntAtOfLocTop.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntAtOfLocTop.lean#L51-L66

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Box
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open GlobalTheory.ColPeriod GlobalTheory.LvT.Built.IsTerm
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}

theorem GlobalTheory.LvT.Built.Box.intAt_of_xiAt (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < R.m) {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
    {p : PtAt R sel mu cst u i} {p' : PtAt R sel mu cst u (i + 1)} {x : HomE X.E (R.N i) (R.N (i + 1))}
    (hx : xiAt Ch sel mu cst L u i b b' p p' x ≠ 0) (P : rowSG Pr sel mu) (s : Fin (R.N i)) (l : Fin (R.N (i + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) ^ cst.A * inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x (Pi.single s 1) l) := by sorry
