-- Prove2me | Theorems.hex_c9.hex_a3.Thm_GlobalTheory_CentralOps_exists_center
-- name    : GlobalTheory.CentralOps.exists_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:53:21.156086+00:00
-- url     : https://prove2.me/theorems/c9a37f54-f28b-52ba-ab04-5b5a3eaa9321
-- title:
--   Central Ops: exists center
-- statement:
--   The Central Ops construction uses the exists center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAutOfMemAutForms.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAutOfMemAutForms.lean#L91-L100

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingRepresentationInjectiveStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslationStatement
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutOfMemAutForms
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.UAut GlobalTheory.Mem.Th GlobalTheory.SiegelSet
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem GlobalTheory.CentralOps.exists_center (hθ : IsInfFam θ) (R : RealPoints θ V) {z : List (ℝ → GA D V) →₀ ℂ}
    (hz : IsCentral D.sp.cm.sig V.gram z) :
    ∃ u ∈ Subalgebra.center ℂ (GlobalTheory.AutFinLit.Env V), ∀ f : SmF θ V, dop z f.1 = (envRepAll R u f).1 := by sorry
