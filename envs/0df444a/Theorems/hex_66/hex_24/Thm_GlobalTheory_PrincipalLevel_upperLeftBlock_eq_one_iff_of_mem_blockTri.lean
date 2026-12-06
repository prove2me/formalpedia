-- Prove2me | Theorems.hex_66.hex_24.Thm_GlobalTheory_PrincipalLevel_upperLeftBlock_eq_one_iff_of_mem_blockTri
-- name    : GlobalTheory.PrincipalLevel.upperLeftBlock_eq_one_iff_of_mem_blockTri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:18:45.321488+00:00
-- url     : https://prove2.me/theorems/662449a6-7e0c-5ff7-85d9-e5dbeb132b54
-- title:
--   Principal Level: upper Left Block eq one iff of mem block Tri
-- statement:
--   The Principal Level construction uses the upper Left Block eq one iff of mem block Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperLeftBlockEqOneIffOfMemBlockTri.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperLeftBlockEqOneIffOfMemBlockTri.lean#L10-L26

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_79.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperLeftBlockEqOneIffOfMemBlockTri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PrincipalLevel

theorem GlobalTheory.PrincipalLevel.upperLeftBlock_eq_one_iff_of_mem_blockTri {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) (h : r = n) (g : GL (Fin n) κ) :
    upperLeftBlock hr g = 1 ↔ g = 1 := by sorry
