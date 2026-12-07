-- Prove2me | Theorems.hex_d1.hex_6e.Thm_GlobalTheory_TraceIdem_nval_nonneg_iff
-- name    : GlobalTheory.TraceIdem.nval_nonneg_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:24.713331+00:00
-- url     : https://prove2.me/theorems/d16ec0d9-f88c-552c-ac3e-f9bf926c1c14
-- title:
--   Trace Idem: nval nonneg iff
-- statement:
--   The Trace Idem construction uses the nval nonneg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceCombinationCoverFormIntegralOverPrime.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceCombinationCoverFormIntegralOverPrime.lean#L16-L35

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoefMove
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_47.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCoverFormPullbackCombinationStatement
import Definitions.hex_d9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceIntegralOfSmallAtOtherPlacesStatement
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseSectionsValuesIntegralAtCoverLiftStatement
import Definitions.hex_b1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceCombinationCoverFormIntegralOverPrime
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.NX Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.CoverRead GlobalTheory.TowerCov GlobalTheory.Member
open scoped TensorProduct Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TraceIdem

theorem GlobalTheory.TraceIdem.nval_nonneg_iff {T : CDVR} {e : ℕ} (he : 0 < e) (z : T.Fr) : 0 ≤ nval T.V e z ↔ valV T.V z ≤ 1 := by sorry
