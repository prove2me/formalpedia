-- Prove2me | Theorems.hex_5f.hex_53.Thm_GlobalTheory_CompanionTheory_LbcKillN_killN
-- name    : GlobalTheory.CompanionTheory.LbcKillN.killN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:35.37218+00:00
-- url     : https://prove2.me/theorems/5f532ed3-4830-5b86-a0ee-35182f09149d
-- title:
--   Lbc Kill N: kill N
-- statement:
--   The Lbc Kill N construction uses the kill N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L275-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L275-L376

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
open PositivityTheory.Lbc

theorem GlobalTheory.CompanionTheory.LbcKillN.killN : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    PositivityTheory.Lbc.admitted k N J θ l → PositivityTheory.Lbc.GoodT k N J θ l t →
    ∀ b ∈ J, ∃ j ∈ J, ∃ a ∈ J ⊓ PositivityTheory.Lbc.Nlo k N, ∃ τ ∈ J ⊓ PositivityTheory.Lbc.Tor k N,
      j⁻¹ * (t * b) * θ j = t * a * τ := by sorry
