-- Prove2me | Theorems.hex_8e.hex_0a.Thm_P2M_GlobalTheory_OnePlacePairs_hasSubst_jet__5ae7accf785f
-- name    : P2M_GlobalTheory_OnePlacePairs_hasSubst_jet__5ae7accf785f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:47.931063+00:00
-- url     : https://prove2.me/theorems/8e0a0902-14f2-44f5-a7e5-df7c1e3d1ec4
-- title:
--   P2 M Global Theory One Place Pairs has Subst jet  5ae7accf785f: P2 M Global Theory One Place Pairs has Subst jet  5ae7accf785f
-- statement:
--   The P2 M Global Theory One Place Pairs has Subst jet  5ae7accf785f construction uses the P2 M Global Theory One Place Pairs has Subst jet  5ae7accf785f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffBivariateSeriesSubstPair.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffBivariateSeriesSubstPair.lean#L84-L85

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_a7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetZ
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_cd.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffBivariateSeriesSubstPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU GlobalTheory.OnePlace Classical
noncomputable section
open GlobalTheory GlobalTheory.OnePlacePairs
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
variable {n' : ℕ} [NeZero n']

theorem P2M_GlobalTheory_OnePlacePairs_hasSubst_jet__5ae7accf785f {r0 r1 : ℕ} : HasSubst (jetLogG p n' (β := Fin r0 × Fin r1)) := by sorry

alias «GlobalTheory».«OnePlacePairs».«hasSubst_jet'» := P2M_GlobalTheory_OnePlacePairs_hasSubst_jet__5ae7accf785f
