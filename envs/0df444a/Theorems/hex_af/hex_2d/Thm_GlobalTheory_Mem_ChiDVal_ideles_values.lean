-- Prove2me | Theorems.hex_af.hex_2d.Thm_GlobalTheory_Mem_ChiDVal_ideles_values
-- name    : GlobalTheory.Mem.ChiDVal.ideles_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:51:40.296319+00:00
-- url     : https://prove2.me/theorems/af2df76f-84f9-5759-936c-1474dd1963ac
-- title:
--   Chi DVal: ideles values
-- statement:
--   The Chi DVal construction uses the ideles values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChiDValuesAndCcTop.lean#L51-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChiDValuesAndCcTop.lean#L51-L86

import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_a3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DtTiedTrue
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiDValuesAndCcTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiDVal
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.ChiDVal.ideles_values {Gp : Type} [CommGroup Gp] (f : Ideles L →* Gp)
    (hU : ∀ a : Ideles L, (∀ v, Valued.v ((a : AdeleRing (𝓞 L) L).2 v) = 1) → f a = 1) (S : Subgroup Gp)
    (hS : ∀ v, f (localIdele L v (atFin v (unif v))) ∈ S) (a : Ideles L) : f a ∈ S := by sorry
