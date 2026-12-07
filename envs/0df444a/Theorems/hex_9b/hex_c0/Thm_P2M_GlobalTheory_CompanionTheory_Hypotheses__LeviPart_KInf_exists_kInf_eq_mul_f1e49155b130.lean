-- Prove2me | Theorems.hex_9b.hex_c0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_exists_kInf_eq_mul_f1e49155b130
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_exists_kInf_eq_mul_f1e49155b130
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:47.072449+00:00
-- url     : https://prove2.me/theorems/9bc0fe0b-374d-5f87-9a26-3fc433f6ea60
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf exists k Inf eq mul f1e49155b130: P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf exists k Inf eq mul f1e49155b130
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf exists k Inf eq mul f1e49155b130 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf exists k Inf eq mul f1e49155b130 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsKInfEqMul.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsKInfEqMul.lean#L30-L49

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormAvgTypeOtherPlace
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.KInf
open GlobalTheory.Published.AutFin
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {ε : D.what₂.Tau → Fin V.rank → Bool}
  {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_exists_kInf_eq_mul_f1e49155b130 (hθ : IsInfFam θ) (hfr : IsFrameFam V ε fr) (κ : ∀ τ, Formalism.REAL.KG (ε τ)) (a : D.what₂.Tau) :
    ∃ y : GA D V, ∀ κ' : ∀ τ, Formalism.REAL.KG (ε τ), (∀ τ, τ ≠ a → κ' τ = κ τ) →
      kInf θ V ε fr κ' = y * kAt θ V a (ε a) (fr a) (κ' a) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«KInf».«exists_kInf_eq_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_exists_kInf_eq_mul_f1e49155b130
