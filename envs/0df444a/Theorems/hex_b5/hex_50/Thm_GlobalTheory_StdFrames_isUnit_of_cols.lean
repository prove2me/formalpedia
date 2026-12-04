-- Prove2me | Theorems.hex_b5.hex_50.Thm_GlobalTheory_StdFrames_isUnit_of_cols
-- name    : GlobalTheory.StdFrames.isUnit_of_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:02:48.665892+00:00
-- url     : https://prove2.me/theorems/b550b8c6-52a6-5af0-b9e0-6d6db0851d81
-- title:
--   Std Frames: is Unit of cols
-- statement:
--   The Std Frames construction uses the is Unit of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L137-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L137-L175

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.StdFrames.isUnit_of_cols {K A : Type} [Field K] [CommRing A] (φ : K →+* A) {n p c : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (P : Matrix (Fin n) (Fin p) K) (γ : GL (Fin p) A) (a : Fin c → Fin n → K)
    (h1 : ∀ b, ∃ d, ∀ i, M i d = (P.map φ * γ.val) i b)
    (h2 : ∀ b, ∃ d, ∃ s : K, s ≠ 0 ∧ ∀ i, M i d = φ (s * a b i))
    (h3 : ∀ y : Fin n → K, ∃ (x : Fin p → K) (t : Fin c → K), y = P *ᵥ x + ∑ b, t b • a b) : IsUnit M := by sorry
