-- Prove2me | Theorems.hex_75.hex_13.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_inter_isom
-- name    : Formalism.L2.AlgTh.ImageLatticeRepresentatives.inter_isom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:11:06.027625+00:00
-- url     : https://prove2.me/theorems/7513b82c-cee6-5b99-af8c-1de642692b28
-- title:
--   Image Lattice Representatives: inter isom
-- statement:
--   The Image Lattice Representatives construction uses the inter isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L104-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L104-L139

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem Formalism.L2.AlgTh.ImageLatticeRepresentatives.inter_isom (H : Sesq V) (H' : Sesq W) (hH : IsHerm H) (hH' : IsHerm H') (g : V ≃ₗ[ℂ] W)
    (hg : IsIsom H H' (g : V →ₗ[ℂ] W)) (α' : W → ℂ) (A B : AddSubgroup V)
    (hα' : IsSemiChar H' (imgLat (g : V →ₗ[ℂ] W) B) α') (hAB : relIdx A B ≠ 0)
    (G : W → ℂ) (hG : G ∈ fixedBy H' α' (imgLat (g : V →ₗ[ℂ] W) A)) (z : V) :
    inter H (fun x => α' (g x)) A B (fun v => G (g v)) z =
      inter H' α' (imgLat (g : V →ₗ[ℂ] W) A) (imgLat (g : V →ₗ[ℂ] W) B) G (g z) := by sorry
