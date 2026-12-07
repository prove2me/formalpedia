-- Prove2me | Theorems.hex_96.hex_50.Thm_GlobalTheory_MovedSplitEq_globLat_both
-- name    : GlobalTheory.MovedSplitEq.globLat_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:53:57.897698+00:00
-- url     : https://prove2.me/theorems/965049aa-811d-5f9d-8f7d-a7a7ebc6bb1d
-- title:
--   Moved Split Eq: glob Lat both
-- statement:
--   The Moved Split Eq construction uses the glob Lat both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupported.lean#L197-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupported.lean#L197-L216

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.MovedSplitEq.globLat_both {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hβ : IsFrame β Λ)
    (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : (p : 𝓞 F) ∈ v.asIdeal) (α : FiniteAdeleRing (𝓞 F) F)
    (hα : ∀ w, w ≠ v → evalV F w α = 0) (g y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (hg : ((1 : E) ⊗ₜ[F] α : E ⊗[F] Formalism.L2.Herm.Af F) • (g.1 - 1) = g.1 - 1) (f : (Fin n → E) →ₗ[𝓞 E] (Fin n → E)) :
    ∃ c : ℕ, (∀ x ∈ (Formalism.UG.CS.globLat (g * y) Λ).comap f, ((p ^ c : ℕ) : 𝓞 E) • x ∈ (Formalism.UG.CS.globLat y Λ).comap f) ∧
      ∀ x ∈ (Formalism.UG.CS.globLat y Λ).comap f, ((p ^ c : ℕ) : 𝓞 E) • x ∈ (Formalism.UG.CS.globLat (g * y) Λ).comap f := by sorry
