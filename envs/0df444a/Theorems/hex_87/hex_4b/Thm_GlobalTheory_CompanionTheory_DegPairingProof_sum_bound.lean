-- Prove2me | Theorems.hex_87.hex_4b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_sum_bound
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.sum_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:14.306034+00:00
-- url     : https://prove2.me/theorems/874bb776-81b9-4284-b8bb-480b09083b01
-- title:
--   Deg Pairing Proof: sum bound
-- statement:
--   The Deg Pairing Proof construction uses the sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L187-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L187-L233

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof

theorem GlobalTheory.CompanionTheory.DegPairingProof.sum_bound {P Q : Type} [Fintype P] (π : Equiv.Perm Q) (b L : ℝ)
    (ci Si Fi Gi : P → ℝ) (cf Sf Ff Gf : Q → ℝ)
    (hcf : (Function.support cf).Finite) (hSf : (Function.support Sf).Finite)
    (hFf : (Function.support Ff).Finite) (hGf : (Function.support Gf).Finite)
    (h1 : ∀ v, ci v ≤ b * (L + Si v) + 2 * (Fi v - Gi v))
    (h2 : ∀ w, cf w ≤ b * Sf w + (Ff w - Gf w) + (Ff (π w) - Gf (π w))) :
    ∑ v, ci v + ∑ᶠ w, cf w ≤ b * (Fintype.card P * L + (∑ v, Si v + ∑ᶠ w, Sf w)) +
      2 * ((∑ v, Fi v + ∑ᶠ w, Ff w) - (∑ v, Gi v + ∑ᶠ w, Gf w)) := by sorry
