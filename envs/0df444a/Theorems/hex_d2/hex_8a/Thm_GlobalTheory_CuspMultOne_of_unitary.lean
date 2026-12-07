-- Prove2me | Theorems.hex_d2.hex_8a.Thm_GlobalTheory_CuspMultOne_of_unitary
-- name    : GlobalTheory.CuspMultOne.of_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:18:44.423488+00:00
-- url     : https://prove2.me/theorems/d28a38e1-3e96-5e1f-ba67-a931625320b2
-- title:
--   Cusp Mult One: of unitary
-- statement:
--   The Cusp Mult One construction uses the of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OfUnitary.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OfUnitary.lean#L15-L31

import Mathlib
import Definitions.hex_46.hex_4f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOneUnitary_14837e2dca937e24
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIsUnitary
import Definitions.hex_dc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspSubZeroVEqTop
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_48.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Published
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspMultOne

theorem GlobalTheory.CuspMultOne.of_unitary : CuspidalMultiplicityOneUnitary → CuspidalMultiplicityOne := by sorry
