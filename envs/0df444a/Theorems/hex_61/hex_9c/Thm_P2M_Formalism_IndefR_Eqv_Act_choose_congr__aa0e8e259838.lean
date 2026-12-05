-- Prove2me | Theorems.hex_61.hex_9c.Thm_P2M_Formalism_IndefR_Eqv_Act_choose_congr__aa0e8e259838
-- name    : P2M_Formalism_IndefR_Eqv_Act_choose_congr__aa0e8e259838
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:40.228489+00:00
-- url     : https://prove2.me/theorems/619ce9c9-62f9-54e3-9c74-322a7b153ca4
-- title:
--   P2 M Formalism Indef R Eqv Act choose congr  aa0e8e259838: P2 M Formalism Indef R Eqv Act choose congr  aa0e8e259838
-- statement:
--   The P2 M Formalism Indef R Eqv Act choose congr  aa0e8e259838 construction uses the P2 M Formalism Indef R Eqv Act choose congr  aa0e8e259838 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L20-L22

import Definitions.hex_14.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PrincipalLevelAction
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)}

theorem P2M_Formalism_IndefR_Eqv_Act_choose_congr__aa0e8e259838 {α : Type*} {p q : α → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x) (e : p = q) :
    hp.choose = hq.choose := by sorry

alias «Formalism».«IndefR».«Eqv».«Act».«choose_congr'» := P2M_Formalism_IndefR_Eqv_Act_choose_congr__aa0e8e259838
