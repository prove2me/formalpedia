-- Prove2me | Theorems.hex_ad.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_alpha_beta_of_isIso
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:21.918542+00:00
-- url     : https://prove2.me/theorems/ada17e39-fe53-5d5f-89a1-20fb5674960b
-- title:
--   Conj: alpha beta of is Iso
-- statement:
--   The Conj construction uses the alpha beta of is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaIsomorphismTransport.lean#L263-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaIsomorphismTransport.lean#L263-L296

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj

theorem GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type)
    [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d),
    IsIso B B₂ φ ψ lam →
      (∀ u, alpha B p (((lin φ 1).map (· ^ p)).mulVec u) = transH φ ψ lam (alpha B₂ p u)) ∧
        ∀ y, beta B p (transH φ ψ lam y) = ((lin ψ 1).transpose.map (· ^ p)).mulVec (beta B₂ p y) := by sorry
