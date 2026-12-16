-- Prove2me | Theorems.hex_8d.hex_6e.Thm_GlobalTheory_T_tupleCharacter_at_basePointDetRoot_rootOfUnity
-- name    : GlobalTheory.T.tupleCharacter_at_basePointDetRoot_rootOfUnity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:40.766481+00:00
-- url     : https://prove2.me/theorems/8d6e2b12-9001-52bb-bc44-725a06a1ae9b
-- title:
--   T: tuple Character at base Point Det Root root Of Unity
-- statement:
--   The T construction uses the tuple Character at base Point Det Root root Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleCharacterAtBasePointDetRootRootOfUnityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleCharacterAtBasePointDetRootRootOfUnityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleCharacterAtBasePointDetRootRootOfUnity
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleCharacterAtBasePointDetRootRootOfUnityStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d9.hex_0b.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_xr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tupleCharacter_at_basePointDetRoot_rootOfUnity : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (Ch₀ : ℕ → Type) (A : TwDat I l Z u a Ch₀), A.Is → ∀ j, j < B.R.m → ∀ i, i ≤ B.R.m → ∀ β, ∃ n : ℕ, 0 < n ∧ A.chr (j + 1) (A.xr i β) ^ n = 1 := by sorry
