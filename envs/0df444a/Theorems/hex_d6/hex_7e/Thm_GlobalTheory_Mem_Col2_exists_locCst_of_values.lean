-- Prove2me | Theorems.hex_d6.hex_7e.Thm_GlobalTheory_Mem_Col2_exists_locCst_of_values
-- name    : GlobalTheory.Mem.Col2.exists_locCst_of_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:33.847766+00:00
-- url     : https://prove2.me/theorems/d67e21e8-bae2-551a-a704-3d9b78e86b23
-- title:
--   Col2: exists loc Cst of values
-- statement:
--   The Col2 construction uses the exists loc Cst of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L178-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L178-L249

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
open Classical

theorem GlobalTheory.Mem.Col2.exists_locCst_of_values (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (G : ChGlob X R.m) (hdeg : ∀ P : rowSG Pr sel mu, DegOneUnram P.1)
    (hW : Ch.WeilTied G.σ₀ G.xi0) (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0)
    (hval : ∀ (j : Fin R.m), ∀ P ∈ Pr.vGs, ∀ qu : X.Eˣ, (qu : X.E) = (qOf P : X.E) →
      ∃ k : X.K, G.σ₀ k = (((G.mu0 j).locK P qu : ℂˣ) : ℂ))
    (M A B Dq : ℕ) (hM : 1 ≤ M) (hA : M ≤ A) (hB : M ≤ B) (hD : 1 ≤ Dq) (sharp : Bool)
    (hsq : ∀ P : rowSG Pr sel mu, ∃ s : X.K, s ^ 2 = (qOf P.1 : X.K))
    (hroot : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∃ ζ : X.K, IsPrimitiveRoot ζ (qOf P.1 ^ Dq)) :
    ∃ cst : LocCst X (rowSG Pr sel mu), cst.Ok ∧ cst.WeilTied G.σ₀ G.xi0 ∧ cst.sharp = sharp ∧
      cst.M = M ∧ cst.A = A ∧ cst.B = B ∧
      (∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
        cst.muq (i + 1) P = (((Ch.muVal ⟨i, h⟩ P.1)⁻¹ * (qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K)) ∧
      (∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ qu : X.Eˣ, (qu : X.E) = (qOf P.1 : X.E) →
        G.σ₀ (cst.muq (i + 1) P) =
          (((G.mu0 ⟨i, h⟩).locK P.1 qu : ℂˣ) : ℂ)⁻¹ * G.σ₀ ((((qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ)) : X.K)) ∧
      (∀ (P : rowSG Pr sel mu) (a : X.E), P.1 ∈ Pr.vGs → IntAt P.1 a →
        cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) ∧
      (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → cst.D P = 1) ∧
      (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.D P = Dq) := by sorry
