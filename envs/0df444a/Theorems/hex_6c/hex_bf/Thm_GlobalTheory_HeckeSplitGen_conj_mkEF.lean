-- Prove2me | Theorems.hex_6c.hex_bf.Thm_GlobalTheory_HeckeSplitGen_conj_mkEF
-- name    : GlobalTheory.HeckeSplitGen.conj_mkEF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:37:56.243485+00:00
-- url     : https://prove2.me/theorems/6cbf4d66-8e97-58b2-8eb9-bf0dfc4918a2
-- title:
--   Hecke Split Gen: conj mk EF
-- statement:
--   The Hecke Split Gen construction uses the conj mk EF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L18-L20

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeSplitGen.conj_mkEF (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (a b : AF F) :
    cAF σ (mkE (F := F) δ (AF F) a b) = mkE (F := F) δ (AF F) a (-b) := by sorry
