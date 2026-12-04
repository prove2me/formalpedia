-- Prove2me | Theorems.hex_52.hex_5c.Thm_GlobalTheory_Hk3_FamModel_not_inertJunk
-- name    : GlobalTheory.Hk3.FamModel.not_inertJunk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:08.931532+00:00
-- url     : https://prove2.me/theorems/525c7afe-758f-5fe9-8304-f211262bf508
-- title:
--   Fam Model: not inert Junk
-- statement:
--   The Fam Model construction uses the not inert Junk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotGoodGenericSign.lean#L91-L108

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

theorem GlobalTheory.Hk3.FamModel.not_inertJunk {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
    (A : FamIn K G Pl0 T m) (t : T) [Nontrivial (A.MtildeCSD t).Forms] :
    ¬ InertJunk (⟨A, fun _ => Set.univ, fun _ k => if k.2 = [0] then (2 : K) • 1 else 1, fun _ _ _ => 1, fun _ e => e⟩ :
      FamIn3 K G Pl0 Unit (List ℕ) T m) := by sorry
