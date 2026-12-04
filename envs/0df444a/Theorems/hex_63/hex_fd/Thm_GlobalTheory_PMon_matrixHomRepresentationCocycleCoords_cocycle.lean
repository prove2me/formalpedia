-- Prove2me | Theorems.hex_63.hex_fd.Thm_GlobalTheory_PMon_matrixHomRepresentationCocycleCoords_cocycle
-- name    : GlobalTheory.PMon.matrixHomRepresentationCocycleCoords_cocycle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:35.048861+00:00
-- url     : https://prove2.me/theorems/63fde2e5-6057-5d11-94be-d7d29379ba74
-- title:
--   PMon: matrix Hom Representation Cocycle Coords cocycle
-- statement:
--   The PMon construction uses the matrix Hom Representation Cocycle Coords cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomRepresentationCocycleRationalContinuous.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomRepresentationCocycleRationalContinuous.lean#L11-L28

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KroneckerTransposeMulVec
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomRepresentationCocycleRationalContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.matrixHomRepresentationCocycleCoords_cocycle {R : Type*} [CommRing R] {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {G : Type*} [Group G] (ρ : G →* GL (a ⊕ b) R) (ρ₁ : G →* GL a R) (ρ₂ : G →* GL b R) (c : G → Matrix a b R)
    (hρ : ∀ g, (ρ g : Matrix (a ⊕ b) (a ⊕ b) R) = Matrix.fromBlocks (ρ₁ g : Matrix a a R) (c g) 0 (ρ₂ g : Matrix b b R))
    (g h : G) :
    extCoc ρ₂ c (g * h) = extCoc ρ₂ c g + ((homRep ρ₁ ρ₂ g : GL (a × b) R) : Matrix (a × b) (a × b) R).mulVec (extCoc ρ₂ c h) := by sorry
