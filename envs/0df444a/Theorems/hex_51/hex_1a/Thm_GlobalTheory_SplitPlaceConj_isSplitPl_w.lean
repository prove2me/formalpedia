-- Prove2me | Theorems.hex_51.hex_1a.Thm_GlobalTheory_SplitPlaceConj_isSplitPl_w
-- name    : GlobalTheory.SplitPlaceConj.isSplitPl_w
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:16:18.985594+00:00
-- url     : https://prove2.me/theorems/511a08bc-8420-5f13-b8a6-d42e6a043f5a
-- title:
--   Split Place Conj: is Split Pl w
-- statement:
--   The Split Place Conj construction uses the is Split Pl w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceOfSplitPlaceRealSubfieldHost.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceOfSplitPlaceRealSubfieldHost.lean#L12-L27

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_14.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHost
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SplitPlaceConj

theorem GlobalTheory.SplitPlaceConj.isSplitPl_w : ∀ (D : D7) (s : SplitPlace D.host.E), IsSplitPl D.host s.w := by sorry
