-- Prove2me | Theorems.hex_62.hex_72.Thm_GlobalTheory_TopExt_mem_hat_sum
-- name    : GlobalTheory.TopExt.mem_hat_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:43:30.033392+00:00
-- url     : https://prove2.me/theorems/627288c9-fb6c-5ae7-a987-f47f6f13e7c7
-- title:
--   Top Ext: mem hat sum
-- statement:
--   The Top Ext construction uses the mem hat sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L162-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L162-L188

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ιf" => inclE (F := F) (E := E) (Formalism.L2.Herm.Af F)
local notation "hat" => Formalism.L2.Herm.hatL (F := F) (E := E)
variable {n k c : ℕ} {M : Matrix (Fin n) (Fin k) E} {a : Matrix (Fin n) (Fin c) E} {Q : Matrix (Fin k) (Fin n) E}
  {C : Matrix (Fin c) (Fin n) E}

theorem GlobalTheory.TopExt.mem_hat_sum (QM : Q * M = 1) (Qa : Q * a = 0) (CM : C * M = 0) (Ca : C * a = 1)
    (sp : M.map ιf * Q.map ιf + a.map ιf * C.map ιf = 1) {Λ : Submodule (𝓞 E) (Fin k → E)}
    {Λ₁ : Submodule (𝓞 E) (Fin c → E)} {Λs : Submodule (𝓞 E) (Fin n → E)}
    (hs : ∀ x, x ∈ Λs ↔ ∃ y ∈ Λ, ∃ u ∈ Λ₁, x = M *ᵥ y + a *ᵥ u) (v) :
    v ∈ hat Λs ↔ Q.map ιf *ᵥ v ∈ hat Λ ∧ C.map ιf *ᵥ v ∈ hat Λ₁ := by sorry
