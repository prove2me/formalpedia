-- Prove2me | Theorems.hex_62.hex_6f.Thm_P2M_GlobalTheory_SplitHecke_Cosets_map_smul__9f6647cee4b3
-- name    : P2M_GlobalTheory_SplitHecke_Cosets_map_smul__9f6647cee4b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:23:39.288842+00:00
-- url     : https://prove2.me/theorems/626fdc9a-6f39-543a-a392-18a6211fe573
-- title:
--   P2 M Global Theory Split Hecke Cosets map smul  9f6647cee4b3: P2 M Global Theory Split Hecke Cosets map smul  9f6647cee4b3
-- statement:
--   The P2 M Global Theory Split Hecke Cosets map smul  9f6647cee4b3 construction uses the P2 M Global Theory Split Hecke Cosets map smul  9f6647cee4b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardCosetsEqSubspacesKernelResidue.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardCosetsEqSubspacesKernelResidue.lean#L42-L45

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorank
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLinearEquivMapEqOfFinrankEq
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.Cosets
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {p : O}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

theorem P2M_GlobalTheory_SplitHecke_Cosets_map_smul__9f6647cee4b3 {m n : ℕ} (c : O) (X : Matrix (Fin m) (Fin n) O) :
    (c • X).map (algebraMap O K) = algebraMap O K c • X.map (algebraMap O K) := by sorry

alias «GlobalTheory».«SplitHecke».«Cosets».«map_smul'» := P2M_GlobalTheory_SplitHecke_Cosets_map_smul__9f6647cee4b3
