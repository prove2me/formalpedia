-- Prove2me | Theorems.hex_93.hex_53.Thm_GlobalTheory_Mem_TypePrimes_psiG_true
-- name    : GlobalTheory.Mem.TypePrimes.psiG_true
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:06:27.282658+00:00
-- url     : https://prove2.me/theorems/9353bc6e-5dcb-5582-84e4-9f5f70fb7f39
-- title:
--   Type Primes: psi G true
-- statement:
--   The Type Primes construction uses the psi G true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiGTrue.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiGTrue.lean#L9-L10

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrimeStatement
import Definitions.hex_a3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiGTrue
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

theorem GlobalTheory.Mem.TypePrimes.psiG_true : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (G : GLoc (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (I.rec7 l Z).host.g), I.IdG l Z G → ∀ ψ, Formalism.L2.Theta.IsStdChar (I.rec7 l Z) ψ (-1) → ∀ (k : Fin 2) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)) (h : ((I.rec7 l Z).host.g k : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal) (ε : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF (I.rec7 l Z).host.F), Formalism.L2.Theta.IsPlaceIdem (I.rec7 l Z) v ε → ∀ c y : 𝓞 (I.rec7 l Z).host.F, Valued.v (algebraMap (I.rec7 l Z).host.F (v.adicCompletion (I.rec7 l Z).host.F) (c : (I.rec7 l Z).host.F) - G.phi k v h (inclE (F := (I.rec7 l Z).host.F) (v.adicCompletion (I.rec7 l Z).host.F) (I.rec7 l Z).host.xi0)) < 1 → ∀ z : v.adicCompletionIntegers (I.rec7 l Z).host.F, (z : v.adicCompletion (I.rec7 l Z).host.F) = algebraMap (I.rec7 l Z).host.F (v.adicCompletion (I.rec7 l Z).host.F) (y : (I.rec7 l Z).host.F) → G.psi0 k v h (IsLocalRing.residue _ z) = ψ (ε * algebraMap (I.rec7 l Z).host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF (I.rec7 l Z).host.F) ((c : (I.rec7 l Z).host.F) * (y : (I.rec7 l Z).host.F) / ((I.rec7 l Z).host.g k : (I.rec7 l Z).host.F))) := by sorry
