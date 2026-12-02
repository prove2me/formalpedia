-- Prove2me | Theorems.hex_ca.hex_a1.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_fourth_tensor_intertwiner
-- name    : Formalism.L2.AlgTh.ImageLatticeRepresentatives.fourth_tensor_intertwiner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:11:06.075434+00:00
-- url     : https://prove2.me/theorems/caa15dcc-2eda-5564-b1f8-ca6a22b29fa4
-- title:
--   Image Lattice Representatives: fourth tensor intertwiner
-- statement:
--   The Image Lattice Representatives construction uses the fourth tensor intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L256-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L256-L282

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.L2.AlgTh.ImageLatticeRepresentatives.fourth_tensor_intertwiner (h : Matrix n n ℂ) (hH : IsHerm (matH h)) (Λ₁ Λ₂ : AddSubgroup (n → ℂ)) (α : (n → ℂ) → ℂ)
    (hα : IsSemiChar (matH h) Λ₂ α) (h12 : relIdx Λ₁ Λ₂ ≠ 0) (θ : (n → ℂ) → ℂ) (hθ : θ ∈ Th (matH h) α Λ₁) :
    tens4 (inter (matH h) α Λ₁ Λ₂ θ) =
      inter (matH (blk4 h)) (fun x => ∏ a, α (slice a x)) (pow4 Λ₁) (pow4 Λ₂) (tens4 θ) := by sorry
