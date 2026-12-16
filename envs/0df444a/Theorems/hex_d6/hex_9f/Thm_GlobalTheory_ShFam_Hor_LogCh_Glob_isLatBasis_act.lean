-- Prove2me | Theorems.hex_d6.hex_9f.Thm_GlobalTheory_ShFam_Hor_LogCh_Glob_isLatBasis_act
-- name    : GlobalTheory.ShFam.Hor.LogCh.Glob.isLatBasis_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:24:57.330067+00:00
-- url     : https://prove2.me/theorems/d69fa37f-8912-5cfb-81d7-af779b649262
-- title:
--   Glob: is Lat Basis act
-- statement:
--   The Glob construction uses the is Lat Basis act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalHolomorphicLatticeBasisConvex.lean#L145-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalHolomorphicLatticeBasisConvex.lean#L145-L168

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvex
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Glob
variable {g r : ℕ}

theorem GlobalTheory.ShFam.Hor.LogCh.Glob.isLatBasis_act {S : Set (Fin g → ℂ)} {l : Fin r → Fin g → ℂ} (hl : IsLatBasis S l) (M : GLZ r) :
    IsLatBasis S (act M.mat l) := by sorry
