-- Prove2me | Theorems.hex_bc.hex_f6.Thm_GlobalTheory_CompanionTheory_LbcKillN_fil_step
-- name    : GlobalTheory.CompanionTheory.LbcKillN.fil_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:35.422784+00:00
-- url     : https://prove2.me/theorems/bcf6e4c5-74c5-53c2-af02-ce42b4de54da
-- title:
--   Lbc Kill N: fil step
-- statement:
--   The Lbc Kill N construction uses the fil step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L21-L46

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
variable {G : Type} [Group G]
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}

theorem GlobalTheory.CompanionTheory.LbcKillN.fil_step (hmJ : Jm ≤ J) (htJ : Jt ≤ J) (hpJ : Jp ≤ J) (hmN : Jm ≤ Nl) (htT : Jt ≤ T) (hpN : Jp ≤ Nu)
    (hfact : ∀ x ∈ J, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ c ∈ Jp, x = a * b * c)
    (huniq : ∀ a ∈ Nl, ∀ a' ∈ Nl, ∀ b ∈ T, ∀ b' ∈ T, ∀ c ∈ Nu, ∀ c' ∈ Nu,
      a * b * c = a' * b' * c' → a = a' ∧ b = b' ∧ c = c')
    (hψp : ∀ x ∈ Jp, ψ x ∈ Jp) (hψm : ∀ x ∈ Jm, ψ⁻¹ x ∈ Jm) (hψt : ∀ x ∈ Jt, ψ⁻¹ x ∈ Jt)
    (hψNl : ∀ x ∈ Jm, ψ x ∈ Nl) (hψT : ∀ x ∈ Jt, ψ x ∈ T)
    {V : Subgroup G} (hV : Fil Jm Jt Jp V) : Fil Jm Jt Jp (V.map ψ.toMonoidHom) := by sorry
