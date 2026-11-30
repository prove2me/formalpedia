-- Prove2me | Theorems.hex_ad.hex_cd.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_inf
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.pair_inf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:10.919397+00:00
-- url     : https://prove2.me/theorems/adcd17e8-44a5-5c70-ba5c-c894f92a8646
-- title:
--   Deg Pairing Proof: pair inf
-- statement:
--   The Deg Pairing Proof construction uses the pair inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L299-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L299-L307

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

theorem GlobalTheory.CompanionTheory.DegPairingProof.pair_inf (hC : ConjPlaces) (x : GA E n) (d : GL (Fin n) E) {κ₁ κ₂ : Type} [Fintype κ₂]
    (M₁ : Matrix (Fin n) κ₁ E) (M₂ : Matrix (Fin n) κ₂ E) (v : InfinitePlace E) :
    ((fr x M₁).map (cV v))ᴴ * ((twConj (thetaA E n) x (ratGL E n d))⁻¹.val).map (cV v) *
        (fr x M₂).map (cV v) =
      (((M₁.map (conjE E))ᵀ * (d⁻¹).val * M₂).map (algebraMap E (Ad E))).map (cV v) := by sorry
