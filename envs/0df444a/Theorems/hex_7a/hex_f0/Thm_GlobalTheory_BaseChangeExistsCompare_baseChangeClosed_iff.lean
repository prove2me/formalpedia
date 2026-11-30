-- Prove2me | Theorems.hex_7a.hex_f0.Thm_GlobalTheory_BaseChangeExistsCompare_baseChangeClosed_iff
-- name    : GlobalTheory.BaseChangeExistsCompare.baseChangeClosed_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:40.53524+00:00
-- url     : https://prove2.me/theorems/7af0cb12-1ce2-59af-8b3a-2858f69b8ac5
-- title:
--   Base Change Exists Compare: base Change Closed iff
-- statement:
--   The Base Change Exists Compare construction uses the base Change Closed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L251-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L251-L253

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.BaseChangeExistsCompare.baseChangeClosed_iff (𝒞 : FamClass) : BaseChangeInertUnramified.BaseChangeClosed 𝒞 ↔ DefiniteFormInstances.ClosedAbsoluteShare 𝒞 := by sorry
