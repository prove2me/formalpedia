-- Prove2me | Theorems.hex_8e.hex_93.Thm_GlobalTheory_SplitCentral_map_mul_scalar
-- name    : GlobalTheory.SplitCentral.map_mul_scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:17.273158+00:00
-- url     : https://prove2.me/theorems/8e93ec56-5c74-56f2-9754-63c9ce7f4665
-- title:
--   Split Central: map mul scalar
-- statement:
--   The Split Central construction uses the map mul scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L48-L52

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.map_mul_scalar {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {n : ℕ} (u : A)
    (M : Matrix (Fin n) (Fin n) A) :
    (M * (u • (1 : Matrix (Fin n) (Fin n) A))).map φ = φ u • M.map φ := by sorry
