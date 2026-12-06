-- Prove2me | Theorems.hex_d4.hex_c5.Thm_GlobalTheory_HeckeAbsArch_absE_archUnit
-- name    : GlobalTheory.HeckeAbsArch.absE_archUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:47.236807+00:00
-- url     : https://prove2.me/theorems/d4c5f811-2dd3-5ce3-909e-d2b408b9aacc
-- title:
--   Hecke Abs Arch: abs E arch Unit
-- statement:
--   The Hecke Abs Arch construction uses the abs E arch Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToIdeleESymm.lean#L112-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToIdeleESymm.lean#L112-L134

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeAbsArch
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeAbsArch.absE_archUnit {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) (c : ℝ) :
    (absE F E (archUnit F E c) : ℝ) = Real.exp (2 * Module.finrank ℚ F * c) := by sorry
