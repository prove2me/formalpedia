-- Prove2me | Theorems.hex_4c.hex_79.Thm_GlobalTheory_Mem_Col2_locK_mem_of_tied
-- name    : GlobalTheory.Mem.Col2.locK_mem_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:44.918461+00:00
-- url     : https://prove2.me/theorems/4c79da0a-e4d3-5715-8f8f-0c2497f10010
-- title:
--   Col2: loc K mem of tied
-- statement:
--   The Col2 construction uses the loc K mem of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L137-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L137-L164

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.Mem.Col2.locK_mem_of_tied (hX : X.Ok) (hPr : Pr.Ok) {m : ℕ} {Ch : Chars X Pr m} {σ₀ : X.K →+* ℂ} {e : Fin m → X.Tau → ℚ}
    {m0 : Fin m → Formalism.L2.Host.HChar X.E} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied σ₀ e m0 eta)
    (he : ∀ j τ, ∃ z : ℤ, e j τ = z) (j : Fin m) (P : HeightOneSpectrum (𝓞 X.E)) (x : X.Eˣ) :
    ∃ k : X.K, σ₀ k = (((m0 j).locK P x : ℂˣ) : ℂ) := by sorry
