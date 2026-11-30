-- Prove2me | Theorems.hex_a1.hex_45.Thm_GlobalTheory_ConjMult_rep_mem_sm
-- name    : GlobalTheory.ConjMult.rep_mem_sm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:48:07.810333+00:00
-- url     : https://prove2.me/theorems/a1452255-2c14-5ea8-9f82-d0966bcf4777
-- title:
--   Conj Mult: rep mem sm
-- statement:
--   The Conj Mult construction uses the rep mem sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexConjugationMapsMultiplicitySpace.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexConjugationMapsMultiplicitySpace.lean#L160-L167

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmStar
import Definitions.hex_e1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjMult
variable {D : D7} {V : HSp D} {S S' : D.what₂.Tau → SPar}

theorem GlobalTheory.ConjMult.rep_mem_sm (M : DSModel V S) (τ : D.what₂.Tau) {g : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) {w : M.H τ} (hw : w ∈ M.sm τ) : M.rep τ g w ∈ M.sm τ := by sorry
