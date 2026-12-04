-- Prove2me | Theorems.hex_4b.hex_f0.Thm_GlobalTheory_Pst_IsModel_local_iff
-- name    : GlobalTheory.Pst.IsModel.local_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:36.681261+00:00
-- url     : https://prove2.me/theorems/4bf0469d-083a-536a-ace0-cc826d079cf6
-- title:
--   Is Model: local iff
-- statement:
--   The Is Model construction uses the local iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L218-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L218-L233

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}

theorem GlobalTheory.Pst.IsModel.local_iff {L₁ L₂ : FinExt l} {r₁ : ↥Gw →* GL (Fin m) ↥L₁.1}
    {r₂ : ↥Gw →* GL (Fin m) ↥L₂.1} (h₁ : IsModel Bw r L₁ r₁) (h₂ : IsModel Bw r L₂ r₂) :
    (Bw.IsCrysE P L₁ r₁ ↔ Bw.IsCrysE P L₂ r₂) ∧ (Bw.IsdRE P L₁ r₁ ↔ Bw.IsdRE P L₂ r₂) ∧
    (Bw.IsPotCrysE P L₁ r₁ ↔ Bw.IsPotCrysE P L₂ r₂) ∧
    ∀ (τ : E →+* Om l) (τ₁ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₁.1) (τ₂ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₂.1),
      IsInduced Bw τ τ₁ → IsInduced Bw τ τ₂ → ∀ a, Bw.multE P L₁ r₁ τ₁ a = Bw.multE P L₂ r₂ τ₂ a := by sorry
