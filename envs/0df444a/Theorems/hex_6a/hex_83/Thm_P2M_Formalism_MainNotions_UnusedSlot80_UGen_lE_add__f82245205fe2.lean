-- Prove2me | Theorems.hex_6a.hex_83.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_lE_add__f82245205fe2
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UGen_lE_add__f82245205fe2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:01.793936+00:00
-- url     : https://prove2.me/theorems/6a834e1a-50df-5c47-a140-b7516a84baf6
-- title:
--   P2 M Formalism Main Notions Unused Slot80 UGen l E add  f82245205fe2: P2 M Formalism Main Notions Unused Slot80 UGen l E add  f82245205fe2
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 UGen l E add  f82245205fe2 construction uses the P2 M Formalism Main Notions Unused Slot80 UGen l E add  f82245205fe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InId0OfMem.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InId0OfMem.lean#L93-L93

import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_bb.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrtFamDet
import Definitions.hex_84.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_InId0OfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_UGen_lE_add__f82245205fe2 (κ κ' : ℕ) : lE W (κ + κ') = lE W κ * lE W κ' := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UGen».«lE_add'» := P2M_Formalism_MainNotions_UnusedSlot80_UGen_lE_add__f82245205fe2
