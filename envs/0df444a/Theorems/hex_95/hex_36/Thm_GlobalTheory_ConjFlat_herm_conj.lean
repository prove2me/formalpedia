-- Prove2me | Theorems.hex_95.hex_36.Thm_GlobalTheory_ConjFlat_herm_conj
-- name    : GlobalTheory.ConjFlat.herm_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:07.890936+00:00
-- url     : https://prove2.me/theorems/953655d1-9944-596c-842f-7c0b41025593
-- title:
--   Conj Flat: herm conj
-- statement:
--   The Conj Flat construction uses the herm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHorizontalLieDeterminantSectionOfConj.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHorizontalLieDeterminantSectionOfConj.lean#L54-L56

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_d8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingPreservingTransportOfConjEmbedding
import Definitions.hex_00.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHorizontalLieDeterminantSectionOfConj
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c8.hex_aa.Thm_GlobalTheory_PeriodCoord_herm_conj
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_SelfCube_herm_conj
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ef.hex_db.Thm_GlobalTheory_UnRep_ReflStep_herm_conj
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm
open GlobalTheory.ArchMetricCompare GlobalTheory.ConjUnif GlobalTheory.ConjTransport GlobalTheory.DetLine
open GlobalTheory GlobalTheory.ConjFlat

theorem GlobalTheory.ConjFlat.herm_conj {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) :
    herm (Hm.map star) (star z) (star w) = star (herm Hm z w) := by sorry
