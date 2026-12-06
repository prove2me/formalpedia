-- Prove2me | Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_EnvCommLie_envRepAll___of_tmul_52da2c96cb1c
-- name    : P2M_GlobalTheory_EnvCommLie_envRepAll___of_tmul_52da2c96cb1c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:54:21.938478+00:00
-- url     : https://prove2.me/theorems/a0ff28c2-8f2e-5231-8880-b8c829d48ab6
-- title:
--   P2 M Global Theory Env Comm Lie env Rep All   of tmul 52da2c96cb1c: P2 M Global Theory Env Comm Lie env Rep All   of tmul 52da2c96cb1c
-- statement:
--   The P2 M Global Theory Env Comm Lie env Rep All   of tmul 52da2c96cb1c construction uses the P2 M Global Theory Env Comm Lie env Rep All   of tmul 52da2c96cb1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L206-L211

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
open Classical

theorem P2M_GlobalTheory_EnvCommLie_envRepAll___of_tmul_52da2c96cb1c (R : RealPoints θ V) (τ : D.what₂.Tau) (c : ℂ) (X : LieAt V τ) :
    envRepAll R (UniversalEnvelopingAlgebra.ι ℂ (DirectSum.of (fun τ => ℂ ⊗[ℝ] LieAt V τ) τ (c ⊗ₜ X))) =
      c • opInf R (atPlace V τ X) := by sorry

alias «GlobalTheory».«EnvCommLie».«envRepAll_ι_of_tmul» := P2M_GlobalTheory_EnvCommLie_envRepAll___of_tmul_52da2c96cb1c
