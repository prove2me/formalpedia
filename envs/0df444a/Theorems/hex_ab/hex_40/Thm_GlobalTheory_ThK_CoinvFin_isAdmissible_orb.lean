-- Prove2me | Theorems.hex_ab.hex_40.Thm_GlobalTheory_ThK_CoinvFin_isAdmissible_orb
-- name    : GlobalTheory.ThK.CoinvFin.isAdmissible_orb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:04.861953+00:00
-- url     : https://prove2.me/theorems/ab40f07e-95fd-525f-8cd0-76c5e38adf13
-- title:
--   Coinv Fin: is Admissible orb
-- statement:
--   The Coinv Fin construction uses the is Admissible orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L115-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L115-L179

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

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

theorem GlobalTheory.ThK.CoinvFin.isAdmissible_orb {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ G V) (ρ : Representation ℂ G U) (hπ : IsAdmissible π) (w : U)
    (hw : w ∈ GlobalTheory.LocTypeGood.imgSpan π ρ) : IsAdmissible (sub ρ (orb ρ w) (orb_stable ρ w)) := by sorry
