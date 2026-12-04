-- Prove2me | Theorems.hex_cd.hex_6d.Thm_GlobalTheory_FockBaseChange_unitMap_mul
-- name    : GlobalTheory.FockBaseChange.unitMap_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:51:31.990982+00:00
-- url     : https://prove2.me/theorems/cd6d7895-2102-5ad7-95e2-2b408851d344
-- title:
--   Fock Base Change: unit Map mul
-- statement:
--   The Fock Base Change construction uses the unit Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialVectorBasisChangeEqSubstitution.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialVectorBasisChangeEqSubstitution.lean#L17-L30

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_fb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.CompactHowe Matrix Complex
open scoped TensorProduct Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockBaseChange
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.FockIndep

theorem GlobalTheory.FockBaseChange.unitMap_mul {m n : ℕ} (B g : Matrix (Fin n) (Fin n) ℂ) (B' h : Matrix (Fin m) (Fin m) ℂ) (i : Fin m)
    (j : Fin n) : unitMap (B * g) (B' * h) i j = ∑ k, ∑ l, (h k i * g⁻¹ j l) • unitMap B B' k l := by sorry
