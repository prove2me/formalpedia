-- Prove2me | Theorems.hex_7f.hex_c5.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_fin
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.pair_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:09.591135+00:00
-- url     : https://prove2.me/theorems/7fc571e8-56b8-518b-b97a-11b96c8b2c43
-- title:
--   Deg Pairing Proof: pair fin
-- statement:
--   The Deg Pairing Proof construction uses the pair fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L309-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L309-L319

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.pair_fin (hC : ConjPlaces) (x : GA E n) (d : GL (Fin n) E) {κ₁ κ₂ : Type} [Fintype κ₂]
    (M₁ : Matrix (Fin n) κ₁ E) (M₂ : Matrix (Fin n) κ₂ E) (π : Equiv.Perm (HeightOneSpectrum (𝓞 E)))
    (ψ : ∀ w, (π w).adicCompletion E ≃+* w.adicCompletion E)
    (hψ : ∀ w (u : Ad E), cW w (conjAd E u) = ψ w (cW (π w) u)) (w : HeightOneSpectrum (𝓞 E)) :
    (((fr x M₁).map (cW (π w))).map (ψ w))ᵀ * ((twConj (thetaA E n) x (ratGL E n d))⁻¹.val).map (cW w) *
        (fr x M₂).map (cW w) =
      (((M₁.map (conjE E))ᵀ * (d⁻¹).val * M₂).map (algebraMap E (Ad E))).map (cW w) := by sorry
