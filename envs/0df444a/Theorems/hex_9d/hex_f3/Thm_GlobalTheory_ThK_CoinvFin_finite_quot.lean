-- Prove2me | Theorems.hex_9d.hex_f3.Thm_GlobalTheory_ThK_CoinvFin_finite_quot
-- name    : GlobalTheory.ThK.CoinvFin.finite_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:32.281973+00:00
-- url     : https://prove2.me/theorems/9df366a9-5d96-52ee-b18d-049cda8d569e
-- title:
--   Coinv Fin: finite quot
-- statement:
--   The Coinv Fin construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L50-L53

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_5d.hex_7f.Thm_GlobalTheory_HeckeVal_finite_quot
import Theorems.hex_c3.hex_25.Thm_GlobalTheory_InertParity_LengthSign_finite_quot
import Theorems.hex_de.hex_66.Thm_GlobalTheory_Published_SvN_finite_quot
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_ThetaInter_finite_quot
import Theorems.hex_6c.hex_7c.Thm_GlobalTheory_UnitaryTheta_GaussPhase_finite_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ThK.CoinvFin.finite_quot {K K' : Subgroup G} (hK : IsCompact (K : Set G)) (hK' : IsOpen (K' : Set G)) :
    Finite (K ⧸ K'.subgroupOf K) := by sorry
