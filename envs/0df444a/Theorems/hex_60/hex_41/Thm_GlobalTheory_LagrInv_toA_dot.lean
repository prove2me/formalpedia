-- Prove2me | Theorems.hex_60.hex_41.Thm_GlobalTheory_LagrInv_toA_dot
-- name    : GlobalTheory.LagrInv.toA_dot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:40.719416+00:00
-- url     : https://prove2.me/theorems/60415190-5480-5ded-8fb6-3691440dbb9f
-- title:
--   Lagr Inv: to A dot
-- statement:
--   The Lagr Inv construction uses the to A dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerThetaLatticeTranslation.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerThetaLatticeTranslation.lean#L20-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_9b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerThetaLatticeTranslation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LagrInv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.LagrInv.toA_dot {κ : Type} [Fintype κ] (a b : κ → F) :
    (fun k => algebraMap F (AF F) (a k)) ⬝ᵥ (fun k => algebraMap F (AF F) (b k)) = algebraMap F (AF F) (a ⬝ᵥ b) := by sorry
