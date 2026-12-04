-- Prove2me | Theorems.hex_83.hex_22.Thm_GlobalTheory_ThetaIntegrand_form_invariant
-- name    : GlobalTheory.ThetaIntegrand.form_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:18.710782+00:00
-- url     : https://prove2.me/theorems/83222798-13a2-54e5-91f2-b906c04c87b5
-- title:
--   Theta Integrand: form invariant
-- statement:
--   The Theta Integrand construction uses the form invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegrandIntegrable.lean#L151-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegrandIntegrable.lean#L151-L156

import Mathlib
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PinnedIntegrability
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct Topology ComplexOrder
open GlobalTheory GlobalTheory.ThetaIntegrand
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G H W : Type} [Group G] [Group H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : G →* H) (Γ : Subgroup G)
  (ρ : G →* Module.End ℂ W) {J : Subgroup H} {χ : J →* ℂˣ} {f : H → W}

theorem GlobalTheory.ThetaIntegrand.form_invariant (hf : f ∈ Bridge.AdForms (π.comp Γ.subtype) (ρ.comp Γ.subtype) J χ) {γ : G} (hγ : γ ∈ Γ) (g : G) :
    ρ (γ * g)⁻¹ (f (π (γ * g))) = ρ g⁻¹ (f (π g)) := by sorry
