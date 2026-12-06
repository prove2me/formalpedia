-- Prove2me | Theorems.hex_8d.hex_16.Thm_GlobalTheory_Mem_TypePrimes_Red_columnCharacter_reduction_eq_exp
-- name    : GlobalTheory.Mem.TypePrimes.Red.columnCharacter_reduction_eq_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:10:49.105795+00:00
-- url     : https://prove2.me/theorems/8d160897-8cad-5140-855e-ac74f4bc0a4a
-- title:
--   Red: column Character reduction eq exp
-- statement:
--   The Red construction uses the column Character reduction eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnCharacterReductionEqExp.lean#L111-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnCharacterReductionEqExp.lean#L111-L219

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes GlobalTheory.Mem.TypePrimes.Red
variable {X : Fields} {Pr : Primes X} {m : ℕ}

theorem GlobalTheory.Mem.TypePrimes.Red.columnCharacter_reduction_eq_exp (Ch : Chars X Pr m) (hPr : Pr.Ok) (cm : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (xi : X.E)
    (hW : Ch.WeilTied σ₀ xi) (t : 𝓞 X.E) (ht : xi * (t : X.E) = 1) (G : GLoc X.F X.E cm.sig Pr.g) (hpi : G.piG = Pr.piG)
    (hsig : ∀ x : 𝓞 X.E, cm.sig (x : X.E) = (X.conjO x : X.E))
    (hpsi : ∀ j v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv X.F v) = σ₀ (Ch.psi0 w (n : 𝓞 X.E ⧸ w.1.asIdeal)))
    (k : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : ((Pr.g k : ℕ) : 𝓞 X.F) ∈ v.asIdeal)
    (hN : Ideal.absNorm v.asIdeal = Pr.g k) (c y : 𝓞 X.F)
    (hc : Valued.v (algebraMap X.F (v.adicCompletion X.F) (c : X.F) -
      G.phi k v h (inclE (F := X.F) (v.adicCompletion X.F) xi)) < 1)
    (z : v.adicCompletionIntegers X.F) (hz : (z : v.adicCompletion X.F) = algebraMap X.F (v.adicCompletion X.F) (y : X.F)) :
    ∃ b : ℕ, c * y - (b : 𝓞 X.F) ∈ v.asIdeal ∧ G.psi0 k v h (IsLocalRing.residue _ z) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℤ) / ((Pr.g k : ℕ) : ℂ)) := by sorry
