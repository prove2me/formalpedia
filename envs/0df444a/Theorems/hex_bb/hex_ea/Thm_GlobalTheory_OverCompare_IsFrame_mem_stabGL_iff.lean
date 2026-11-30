-- Prove2me | Theorems.hex_bb.hex_ea.Thm_GlobalTheory_OverCompare_IsFrame_mem_stabGL_iff
-- name    : GlobalTheory.OverCompare.IsFrame.mem_stabGL_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:57:07.507862+00:00
-- url     : https://prove2.me/theorems/bbea5cbc-8383-436d-9945-e5823ae09006
-- title:
--   Is Frame: mem stab GL iff
-- statement:
--   The Is Frame construction uses the mem stab GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L365-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L365-L381

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.OverCompare.IsFrame.mem_stabGL_iff {Λ : Submodule O (n → K)} {b : GL n K} (h : IsFrame Λ b)
    (g : GL n K) : g ∈ stabGL Λ ↔ b⁻¹ * g * b ∈ (bc (n := n) (algebraMap O K)).range := by sorry
