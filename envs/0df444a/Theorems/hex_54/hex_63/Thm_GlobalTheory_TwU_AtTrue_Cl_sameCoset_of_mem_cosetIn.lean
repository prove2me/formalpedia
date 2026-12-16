-- Prove2me | Theorems.hex_54.hex_63.Thm_GlobalTheory_TwU_AtTrue_Cl_sameCoset_of_mem_cosetIn
-- name    : GlobalTheory.TwU.AtTrue.Cl.sameCoset_of_mem_cosetIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:45.056939+00:00
-- url     : https://prove2.me/theorems/546310bf-a355-5295-96bd-c46781e3a2d6
-- title:
--   Cl: same Coset of mem coset In
-- statement:
--   The Cl construction uses the same Coset of mem coset In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SameCosetOfMemCosetIn.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SameCosetOfMemCosetIn.lean#L9-L50

import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIsStd
import Definitions.hex_8b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCosetOfMemCosetIn
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue GlobalTheory.TwU.AtTrue.Cl
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.AtTrue GlobalTheory.TwU.AtTrue.Cl
open Classical

theorem GlobalTheory.TwU.AtTrue.Cl.sameCoset_of_mem_cosetIn {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)}
    {S : Set ℕ} {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ} (p : PtAt R sel mu cst u j)
    (h : j + 1 = R.m) (P : rowSG Pr sel mu) {z z' : Sp X.E (R.N j)} (hz : z ∈ cosetIn p P) (hz' : z' ∈ cosetIn p P) :
    SameCoset sel mu cst P z z' := by sorry
