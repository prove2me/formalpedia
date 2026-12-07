-- Prove2me | Theorems.hex_97.hex_88.Thm_GlobalTheory_T_fockPolynomial_tmul_schwartzBruhat_mem_algebraicData
-- name    : GlobalTheory.T.fockPolynomial_tmul_schwartzBruhat_mem_algebraicData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:46.806169+00:00
-- url     : https://prove2.me/theorems/9788a07b-c7f9-564b-b4b1-cd52ceb17886
-- title:
--   T: fock Polynomial tmul schwartz Bruhat mem algebraic Data
-- statement:
--   The T construction uses the fock Polynomial tmul schwartz Bruhat mem algebraic Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialTmulSchwartzBruhatMemAlgebraicDataStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialTmulSchwartzBruhatMemAlgebraicDataStatement.lean#L10-L15

import Mathlib
import Definitions.hex_92.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialTmulSchwartzBruhatMemAlgebraicData
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_fd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGaussEqZero
import Definitions.hex_de.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialTmulSchwartzBruhatMemAlgebraicDataStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockPolynomial_tmul_schwartzBruhat_mem_algebraicData : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n} {W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d} (M : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model σ X W) (ψ : AddChar (AF F) ℂ)
    (τ : ∀ w : InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w), M.IsGood ψ →
    ∀ f ∈ M.Pol ψ τ, ∀ g ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F),
      GlobalTheory.WeilM.pureA F f g ∈ GlobalTheory.SquareAgree.algD M ψ τ := by sorry
