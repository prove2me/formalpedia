-- Prove2me | Theorems.hex_a5.hex_78.Thm_GlobalTheory_Hk3_FamModel_trISepWith_self
-- name    : GlobalTheory.Hk3.FamModel.trISepWith_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:32.511566+00:00
-- url     : https://prove2.me/theorems/a5784fa1-fdad-5c4d-b743-d67f370472fb
-- title:
--   Fam Model: tr ISep With self
-- statement:
--   The Fam Model construction uses the tr ISep With self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L171-L172

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotGoodGenericSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.FamModel
open Formalism.L2.Col
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m)

theorem GlobalTheory.Hk3.FamModel.trISepWith_self : TrISepWith A3 A3.trI ↔ A3.fam3.TrISep := by sorry
