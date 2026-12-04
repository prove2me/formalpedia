-- Prove2me | Theorems.hex_87.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_equivariant_06bc82f4d9ec
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_equivariant_06bc82f4d9ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:20.554484+00:00
-- url     : https://prove2.me/theorems/87be8d0c-4e34-52a8-93f1-0fe1b8d808e0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA d Rep equivariant 06bc82f4d9ec: P2 M Global Theory Companion Theory Hypotheses  HCA d Rep equivariant 06bc82f4d9ec
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA d Rep equivariant 06bc82f4d9ec construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA d Rep equivariant 06bc82f4d9ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionConjugation.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionConjugation.lean#L19-L55

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_98.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_equivariant_06bc82f4d9ec : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G), π g (dRep π X v) = dRep π (g * X * g⁻¹) (π g v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«dRep_equivariant» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_equivariant_06bc82f4d9ec
