-- Prove2me | Theorems.hex_78.hex_37.Thm_GlobalTheory_TameParahoric_residue_eq_zero_iff_val_lt
-- name    : GlobalTheory.TameParahoric.residue_eq_zero_iff_val_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:19:00.004387+00:00
-- url     : https://prove2.me/theorems/7837499d-58df-48c0-aa32-a1ab0bd64dd7
-- title:
--   Tame Parahoric: residue eq zero iff val lt
-- statement:
--   The Tame Parahoric construction uses the residue eq zero iff val lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriTorusCharVectorOfParahoricDetCharVect.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriTorusCharVectorOfParahoricDetCharVect.lean#L14-L18

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriTorusCharVectorOfParahoricDetCharVect
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.TameParahoric
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TameParahoric.residue_eq_zero_iff_val_lt (x : 𝒪[k]) :
    IsLocalRing.residue 𝒪[k] x = 0 ↔ valuation k (algebraMap 𝒪[k] k x) < 1 := by sorry
