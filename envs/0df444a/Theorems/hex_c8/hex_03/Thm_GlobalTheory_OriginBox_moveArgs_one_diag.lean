-- Prove2me | Theorems.hex_c8.hex_03.Thm_GlobalTheory_OriginBox_moveArgs_one_diag
-- name    : GlobalTheory.OriginBox.moveArgs_one_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:28:49.347034+00:00
-- url     : https://prove2.me/theorems/c80387a9-0a45-5138-81a6-fa487ac3edd6
-- title:
--   Origin Box: move Args one diag
-- statement:
--   The Origin Box construction uses the move Args one diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryVectorUniformizerExponent.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryVectorUniformizerExponent.lean#L35-L40

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.OriginBox
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type*} [Field k]
variable (G : Grid k)
variable [ValuativeRel k]
variable {G}

theorem GlobalTheory.OriginBox.moveArgs_one_diag (g : G.VertexGroup) (d : ∀ X : ℕ × ℕ, Fin (G.rank X) → kˣ)
    (hg : ∀ X, g X = diagGL (d X)) (z : G.Args) (b : Edge) (r : Fin (G.rank b.tgt)) (s : Fin (G.rank b.src)) :
    G.moveArgs .one g z b r s = (d b.tgt r : k) * z b r s * ((d b.src s)⁻¹ : kˣ) := by sorry
