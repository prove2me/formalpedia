-- Prove2me | Theorems.hex_bb.hex_dd.Thm_GlobalTheory_ThetaIntegrand_ext_invariant
-- name    : GlobalTheory.ThetaIntegrand.ext_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:56:00.384714+00:00
-- url     : https://prove2.me/theorems/bbdd1d03-175e-537c-a883-681d237cbb67
-- title:
--   Theta Integrand: ext invariant
-- statement:
--   The Theta Integrand construction uses the ext invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegrandIntegrable.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegrandIntegrable.lean#L186-L188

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

theorem GlobalTheory.ThetaIntegrand.ext_invariant {V : HSp D} (c : CoefA V) {J : Subgroup (Bridge.Gf V)} {χ : J →* ℂˣ} {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J χ) : ∀ γ ∈ GQ V, ∀ g, c.ext f (γ * g) = c.ext f g := by sorry
