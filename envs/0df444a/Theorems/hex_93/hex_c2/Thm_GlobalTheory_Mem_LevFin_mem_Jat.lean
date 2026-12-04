-- Prove2me | Theorems.hex_93.hex_c2.Thm_GlobalTheory_Mem_LevFin_mem_Jat
-- name    : GlobalTheory.Mem.LevFin.mem_Jat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:52:50.779711+00:00
-- url     : https://prove2.me/theorems/93c2b48d-4e92-5232-b72d-76a5f552fba5
-- title:
--   Lev Fin: mem Jat
-- statement:
--   The Lev Fin construction uses the mem Jat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L137-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L137-L169

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin

theorem GlobalTheory.Mem.LevFin.mem_Jat {X : Fields} {Pr : Primes X} {R : Ranks} (sharp : Bool) (j : ℕ) (w : HeightOneSpectrum (𝓞 X.E)) (g : AutY X R j)
    (hs : g ∈ stabL X.E _ (lamYat (Pr := Pr) j w))
    (hc : ∀ x ∈ lamYat (Pr := Pr) (R := R) j w, (qOf w : X.E)⁻¹ • (g x - x) ∈ lamYat (Pr := Pr) (R := R) j w) :
    g ∈ Jat (Pr := Pr) sharp j w := by sorry
