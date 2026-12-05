-- Prove2me | Theorems.hex_50.hex_ce.Thm_P2M_Formalism_IndefR_Eqv_Act_idemOf_coeff__bcc19fadffd7
-- name    : P2M_Formalism_IndefR_Eqv_Act_idemOf_coeff__bcc19fadffd7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:41.806023+00:00
-- url     : https://prove2.me/theorems/50ceb54d-2002-5d74-b650-c7d89472a084
-- title:
--   P2 M Formalism Indef R Eqv Act idem Of coeff  bcc19fadffd7: P2 M Formalism Indef R Eqv Act idem Of coeff  bcc19fadffd7
-- statement:
--   The P2 M Formalism Indef R Eqv Act idem Of coeff  bcc19fadffd7 construction uses the P2 M Formalism Indef R Eqv Act idem Of coeff  bcc19fadffd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L108-L110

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
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]

theorem P2M_Formalism_IndefR_Eqv_Act_idemOf_coeff__bcc19fadffd7 (X : Finset (G → K)) (t : G) :
    (idemOf X).coeff t = ∑ χ ∈ X, χ 1 / (Fintype.card G : K) * χ t⁻¹ := by sorry

alias «Formalism».«IndefR».«Eqv».«Act».«idemOf_coeff'» := P2M_Formalism_IndefR_Eqv_Act_idemOf_coeff__bcc19fadffd7
