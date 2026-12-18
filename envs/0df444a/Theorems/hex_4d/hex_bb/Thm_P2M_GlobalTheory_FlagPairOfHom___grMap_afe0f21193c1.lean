-- Prove2me | Theorems.hex_4d.hex_bb.Thm_P2M_GlobalTheory_FlagPairOfHom___grMap_afe0f21193c1
-- name    : P2M_GlobalTheory_FlagPairOfHom___grMap_afe0f21193c1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:46:30.109814+00:00
-- url     : https://prove2.me/theorems/4dbb006c-fffd-5f0e-998e-f009336e0c36
-- title:
--   P2 M Global Theory Flag Pair Of Hom   gr Map afe0f21193c1: P2 M Global Theory Flag Pair Of Hom   gr Map afe0f21193c1
-- statement:
--   The P2 M Global Theory Flag Pair Of Hom   gr Map afe0f21193c1 construction uses the P2 M Global Theory Flag Pair Of Hom   gr Map afe0f21193c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagPairGenericIso.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagPairGenericIso.lean#L55-L56

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfSubbundleSameRankStatement
import Definitions.hex_59.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubbundleCompIsIso
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_54.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagPairGenericIso
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.FlagPairOfHom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
  {E E' : B.X.Modules} (ψ : E' ⟶ E) [IsIso (B.genRes.map ψ)] {r : ℕ} {fl : Vert.Flag E r}
  {fl' : Vert.Flag E' r} (a : ∀ i, fl'.F i ⟶ fl.F i) (ha : ∀ i, a i ≫ fl.ι i = fl'.ι i ≫ ψ)

theorem P2M_GlobalTheory_FlagPairOfHom___grMap_afe0f21193c1 (i : Fin r) : fl'.π i ≫ grMap ψ a ha i = a i.succ ≫ fl.π i := by sorry

alias «GlobalTheory».«FlagPairOfHom».«π_grMap» := P2M_GlobalTheory_FlagPairOfHom___grMap_afe0f21193c1
