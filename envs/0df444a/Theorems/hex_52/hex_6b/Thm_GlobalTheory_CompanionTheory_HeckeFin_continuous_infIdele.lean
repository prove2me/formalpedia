-- Prove2me | Theorems.hex_52.hex_6b.Thm_GlobalTheory_CompanionTheory_HeckeFin_continuous_infIdele
-- name    : GlobalTheory.CompanionTheory.HeckeFin.continuous_infIdele
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:17.840148+00:00
-- url     : https://prove2.me/theorems/526b75cb-9650-536e-8d24-e0e94df2a238
-- title:
--   Hecke Fin: continuous inf Idele
-- statement:
--   The Hecke Fin construction uses the continuous inf Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenEmbeddingVal.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenEmbeddingVal.lean#L16-L17

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenEmbeddingVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFin
variable (L : Type) [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.HeckeFin.continuous_infIdele : Continuous (infIdele L) := by sorry
