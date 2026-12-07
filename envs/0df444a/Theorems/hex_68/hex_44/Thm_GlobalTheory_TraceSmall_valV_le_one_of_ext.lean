-- Prove2me | Theorems.hex_68.hex_44.Thm_GlobalTheory_TraceSmall_valV_le_one_of_ext
-- name    : GlobalTheory.TraceSmall.valV_le_one_of_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:09.251088+00:00
-- url     : https://prove2.me/theorems/684485d9-baf4-529e-b70b-c23b12d186e8
-- title:
--   Trace Small: val V le one of ext
-- statement:
--   The Trace Small construction uses the val V le one of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L14-L25

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Definitions.hex_2b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceIntegralOfSmallAtOtherPlaces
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
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped WithZero
open GlobalTheory GlobalTheory.TraceSmall

theorem GlobalTheory.TraceSmall.valV_le_one_of_ext {T T' : CDVR} (i : T.Fr →+* T'.Fr) {e' : ℕ} (he' : 0 < e')
    (hv : ∀ z : T.Fr, z ≠ 0 → vV T'.V (i z) = (e' : ℤ) * vV T.V z) (z : T.Fr) :
    valV T'.V (i z) ≤ 1 ↔ valV T.V z ≤ 1 := by sorry
