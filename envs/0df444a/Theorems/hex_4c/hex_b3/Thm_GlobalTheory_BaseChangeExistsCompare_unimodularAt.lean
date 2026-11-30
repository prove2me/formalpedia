-- Prove2me | Theorems.hex_4c.hex_b3.Thm_GlobalTheory_BaseChangeExistsCompare_unimodularAt
-- name    : GlobalTheory.BaseChangeExistsCompare.unimodularAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:28:39.510964+00:00
-- url     : https://prove2.me/theorems/4cb3f610-b993-5f5e-a68e-ed9542436fca
-- title:
--   Base Change Exists Compare: unimodular At
-- statement:
--   The Base Change Exists Compare construction uses the unimodular At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L150-L158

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

theorem GlobalTheory.BaseChangeExistsCompare.unimodularAt (D : D7) (j : ℕ) (w : PlE D.host) : letI := D.host.cmStar
    Formalism.HermitianLatticesTheory.IsUnimodularAt (DefiniteFormInstances.Vsp D j).hT w.asIdeal (DefiniteFormInstances.Vsp D j).L0 := by sorry
