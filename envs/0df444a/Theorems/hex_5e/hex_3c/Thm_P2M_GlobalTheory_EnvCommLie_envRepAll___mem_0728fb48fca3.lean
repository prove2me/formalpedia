-- Prove2me | Theorems.hex_5e.hex_3c.Thm_P2M_GlobalTheory_EnvCommLie_envRepAll___mem_0728fb48fca3
-- name    : P2M_GlobalTheory_EnvCommLie_envRepAll___mem_0728fb48fca3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:18:27.820905+00:00
-- url     : https://prove2.me/theorems/5e3c4eb6-3509-568d-87de-1d38ed519857
-- title:
--   P2 M Global Theory Env Comm Lie env Rep All   mem 0728fb48fca3: P2 M Global Theory Env Comm Lie env Rep All   mem 0728fb48fca3
-- statement:
--   The P2 M Global Theory Env Comm Lie env Rep All   mem 0728fb48fca3 construction uses the P2 M Global Theory Env Comm Lie env Rep All   mem 0728fb48fca3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L214-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean#L214-L223

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem P2M_GlobalTheory_EnvCommLie_envRepAll___mem_0728fb48fca3 (R : RealPoints θ V) (x : GlobalTheory.AutFinLit.LieC V) :
    envRepAll R (UniversalEnvelopingAlgebra.ι ℂ x) ∈ Algebra.adjoin ℂ (Set.range (opInf R)) := by sorry

alias «GlobalTheory».«EnvCommLie».«envRepAll_ι_mem» := P2M_GlobalTheory_EnvCommLie_envRepAll___mem_0728fb48fca3
